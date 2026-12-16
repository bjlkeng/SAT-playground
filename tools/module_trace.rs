// Compiled only in the copy made by module_trail.py. Record pre-decision
// assignments in the solver's internal numbering, also for new variables.
use crate::internal::{fixed, Solver};
use crate::watch::{watch_is_binary, watch_lit};
use std::fs::File;
use std::io::{BufWriter, Seek, Write};
use std::path::PathBuf;

fn signed(l: u32) -> i32 {
    let v = (l / 2 + 1) as i32;
    if l & 1 == 0 {
        v
    } else {
        -v
    }
}

// The live binary watches contain each pair twice. Longer clauses include
// learned clauses. Simplify only by values fixed at the root.
fn snapshot(s: &Solver, mut out: BufWriter<File>) {
    assert!(s.watching);
    writeln!(out, "p cnf {} {:20}", s.vars, 0).unwrap();
    let mut raw = 0;
    let mut count = 0u64;
    let mut clause = |lits: &[u32]| {
        raw += 1;
        if lits.iter().any(|&l| fixed(s, l) > 0) {
            return;
        }
        let mut width = 0;
        for &l in lits {
            if fixed(s, l) == 0 {
                write!(out, "{} ", signed(l)).unwrap();
                width += 1;
            }
        }
        assert!(width >= 2);
        writeln!(out, "0").unwrap();
        count += 1;
    };
    for l in 0..s.lits() {
        let v = s.watches[l as usize];
        let mut p = v.begin;
        while p < v.end {
            let w = s.vectors.stack[p];
            if watch_is_binary(w) {
                let other = watch_lit(w);
                if l <= other {
                    clause(&[l, other]);
                }
                p += 1;
            } else {
                p += 2;
            }
        }
    }
    let mut r = 0;
    while (r as u64) < s.arena.size_wards() {
        let c = s.arena.clause(r);
        if !c.garbage() {
            clause(c.lits());
        }
        r = s.arena.next_clause_ref(r);
    }
    assert_eq!(raw, s.statistics.clauses());
    out.rewind().unwrap();
    writeln!(out, "p cnf {} {:20}", s.vars, count).unwrap();
    out.flush().unwrap();
}

#[derive(Default)]
pub struct Trace {
    dir: Option<PathBuf>,
    next: usize,
    left: usize,
    previous: Vec<i8>,
    file: Option<BufWriter<File>>,
}

impl Trace {
    pub fn start(s: &Solver) -> Self {
        let mut trace = Self::default();
        if s.trace_main {
            trace.dir = std::env::var_os("MODULE_TRACE").map(PathBuf::from);
        }
        trace
    }

    // Never carry a snapshot across database reduction or simplification.
    pub fn stop(&mut self) {
        if let Some(mut file) = self.file.take() {
            file.flush().unwrap();
        }
        self.left = 0;
    }

    pub fn before(&mut self, s: &Solver) {
        let Some(dir) = &self.dir else { return };
        let conflicts = s.statistics.conflicts;
        if let Some(&point) = [1000, 10000].get(self.next) {
            if conflicts >= point {
                assert_eq!(self.left, 0);
                snapshot(
                    s,
                    BufWriter::new(File::create(dir.join(format!("{point}.cnf"))).unwrap()),
                );
                self.file = Some(BufWriter::new(
                    File::create(dir.join(format!("{point}.trail"))).unwrap(),
                ));
                self.previous = vec![0; s.vars as usize];
                self.next += 1;
                self.left = 1024;
            }
        }
        let Some(file) = self.file.as_mut() else {
            return;
        };
        assert_eq!(s.vars as usize, self.previous.len());
        write!(file, "{conflicts} {} {}", s.statistics.decisions, s.level).unwrap();
        // A signed literal toggles on assignment and on undo. Include
        // root values even after the solver has flushed its trail.
        for (i, old) in self.previous.iter_mut().enumerate() {
            let now = s.values[2 * i];
            if now != *old {
                for val in [*old, now] {
                    if val != 0 {
                        write!(file, " {}", val as i32 * (i as i32 + 1)).unwrap();
                    }
                }
                *old = now;
            }
        }
    }

    pub fn after(&mut self, s: &Solver) {
        let Some(file) = self.file.as_mut() else {
            return;
        };
        writeln!(file, " {}", signed(*s.trail.last().unwrap())).unwrap();
        self.left -= 1;
        if self.left == 0 {
            self.stop();
        }
    }
}
