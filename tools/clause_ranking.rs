// Shared by the replay and live insertion pilots in private builds.
use crate::resources::process_time;
use std::cmp::Reverse;
use std::io::{BufWriter, Write};
use std::path::PathBuf;

const SAMPLES: usize = 64;
const STRIDE: u64 = 16;

pub fn due(conflicts: u64, decisions: u64) -> bool {
    conflicts >= 500 && decisions % STRIDE == 0
}

#[derive(Default)]
pub struct History {
    rows: Vec<(u64, u64, Vec<i8>)>,
    copies: usize,
    next: usize,
    names: Vec<i32>,
    seconds: f64,
}

// Use the solver's signed literal values. A pair can be false even if
// the third literal is true and there is nothing left to propagate.
fn pair(values: &[i8], [a, b, c]: [u32; 3]) -> bool {
    let false_lit = |l: u32| u8::from(values[l as usize] < 0);
    false_lit(a) + false_lit(b) + false_lit(c) >= 2
}

impl History {
    pub fn sample(&mut self, conflicts: u64, decisions: u64, values: &[i8], names: &[i32]) -> bool {
        if !due(conflicts, decisions) {
            return true;
        }
        let start = process_time();
        // Deleting learned clauses need not change a single variable.
        // Discard history only if the signed mapping actually changed.
        if values.len() != 2 * names.len() {
            return false;
        }
        if self.names != names {
            self.rows.clear();
            self.next = 0;
            let bytes = SAMPLES * values.len() + std::mem::size_of_val(names);
            if bytes > 64 << 20 || crate::room::ask(bytes as u64).is_err() {
                return false;
            }
            self.names = names.to_vec();
            self.rows.reserve_exact(SAMPLES);
        }
        if self.rows.len() < SAMPLES {
            self.rows.push((decisions, conflicts, values.to_vec()));
        } else {
            let row = &mut self.rows[self.next];
            row.0 = decisions;
            row.1 = conflicts;
            row.2.copy_from_slice(values);
            self.next = (self.next + 1) % SAMPLES;
        }
        self.copies += 1;
        self.seconds += process_time() - start;
        true
    }

    pub fn retain_mapping(&mut self, names: &[i32]) -> usize {
        if self.names != names {
            self.rows.clear();
        }
        self.rows.len()
    }

    pub fn score(&self, clause: [u32; 3]) -> u8 {
        self.rows
            .iter()
            .filter(|(_, _, values)| pair(values, clause))
            .count() as u8
    }

    #[allow(dead_code)] // Only the replay driver writes out the samples.
    pub fn freeze(&self, clauses: &[[u32; 3]], names: &[i32]) {
        let start = process_time();
        assert!(!self.rows.is_empty() && self.names == names);
        assert!(clauses
            .iter()
            .flatten()
            .all(|l| names[(*l >> 1) as usize] != 0));
        let mut order = vec![(Reverse(0u8), 0usize); clauses.len()];
        for (i, key) in order.iter_mut().enumerate() {
            key.1 = i;
        }
        for (_, _, values) in &self.rows {
            for (key, &clause) in order.iter_mut().zip(clauses) {
                (key.0).0 += u8::from(pair(values, clause));
            }
        }
        // The original index breaks ties by the earlier queue rule.
        order.sort_unstable();
        let ranking = process_time() - start;
        // Everything below is for independent checks, outside the timers.
        let dir = PathBuf::from(std::env::var_os("MODULE_TRACE").unwrap());
        let mut file = BufWriter::new(std::fs::File::create(dir.join("scores")).unwrap());
        for (Reverse(hits), i) in order {
            let [a, b, c] = clauses[i];
            writeln!(file, "{i} {a} {b} {c} {hits}").unwrap();
        }
        file.flush().unwrap();
        let mut file = BufWriter::new(std::fs::File::create(dir.join("history")).unwrap());
        let mut rows = self.rows.iter().collect::<Vec<_>>();
        rows.sort_unstable_by_key(|r| r.0);
        let mut bytes = 0;
        for (decision, conflicts, values) in rows {
            println!("c rank-sample {decision} {conflicts}");
            bytes += values.len();
            // One byte per variable. The solver stores both polarities.
            for x in values.chunks_exact(2) {
                assert_eq!(x[0], -x[1]);
                file.write_all(&[x[0] as u8]).unwrap();
            }
        }
        file.flush().unwrap();
        println!(
            "c rank samples={} copies={} bytes={bytes} mapping_bytes={} sample_us={} score_us={}",
            self.rows.len(),
            self.copies,
            std::mem::size_of_val(self.names.as_slice()),
            (1e6 * self.seconds).round() as u64,
            (1e6 * ranking).round() as u64
        );
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn signed_pairs_include_satisfied_clauses() {
        // x or not y or z, with x false and y true.
        assert!(pair(&[-1, 1, 1, -1, 0, 0], [0, 3, 4]));
        assert!(pair(&[-1, 1, 1, -1, 1, -1], [0, 3, 4]));
        assert!(!pair(&[-1, 1, -1, 1, 0, 0], [0, 3, 4]));
    }

    #[test]
    fn only_samples_in_the_selection_mapping_can_score() {
        let mut h = History::default();
        let names = [7, 8, 9];
        assert!(h.sample(502, 16, &[-1, 1, 1, -1, 0, 0], &names));
        assert_eq!(h.retain_mapping(&names), 1);
        assert_eq!(h.score([0, 3, 4]), 1);
        assert_eq!(h.score([0, 2, 4]), 0);
        assert_eq!(h.retain_mapping(&[7, -8, 9]), 0);
        assert_eq!(h.score([0, 3, 4]), 0);
    }

    #[test]
    fn history_wraps_and_resets() {
        let mut h = History::default();
        h.sample(499, 16, &[1, -1], &[7]);
        h.sample(500, 17, &[1, -1], &[7]);
        assert!(h.rows.is_empty());
        for i in 1..=65 {
            h.sample(500, i * STRIDE, &[1, -1], &[7]);
        }
        assert_eq!(h.rows.len(), 64);
        assert_eq!(h.rows.iter().map(|r| r.0).min(), Some(2 * STRIDE));
        h.sample(700, 66 * STRIDE, &[1, -1], &[-7]);
        assert_eq!(h.rows.len(), 1);
        assert_eq!(h.rows[0].0, 66 * STRIDE);
    }
}
