// Not in kissat. Choose one existing schedule after parsing, before search.
// Training and the meaning of each feature are in tools/mode_selector.py.
// No file name, family label or result is available to the classifier.

use crate::internal::Solver;

const LIMIT: usize = 32_768;
type Features = [u32; 13];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Choice {
    Default,
    Focus,
    Stable,
}

include!("mode_centers.rs");

fn ratio(a: u64, b: u64) -> u32 {
    (1000 * a / b.max(1)) as u32
}

// Count complete clauses only, including their terminating zeros. The last
// partial clause in the sample does not affect any of the fractions.
fn features(variables: u32, clauses: u64, sample: &[i32]) -> Features {
    let mut counts = [0u64; 8];
    let (mut width, mut positive, mut last) = (0, 0, 0);
    let (mut ends, mut literals, mut plus, mut changes) = (0, 0, 0, 0);
    for &lit in sample {
        if lit != 0 {
            width += 1;
            positive += u64::from(lit > 0);
            continue;
        }
        if ends != 0 && last != width {
            changes += 1;
        }
        ends += 1;
        literals += width;
        plus += positive;
        let tests = [
            width == 1,
            width == 2,
            width == 3,
            width >= 9,
            positive == width,
            positive == 0,
            positive <= 1,
            width - positive <= 1,
        ];
        for (count, yes) in counts.iter_mut().zip(tests) {
            *count += u64::from(yes);
        }
        last = width;
        width = 0;
        positive = 0;
    }
    let mut result = [0; 13];
    result[0] = u32::BITS - variables.leading_zeros();
    result[1] = ratio(clauses, clauses + u64::from(variables));
    result[2] = ratio(ends, ends + literals);
    for (dst, value) in result[3..11].iter_mut().zip(counts) {
        *dst = ratio(value, ends);
    }
    result[11] = ratio(plus, literals);
    result[12] = ratio(changes, ends.saturating_sub(1));
    result
}

// Sum absolute differences in parts per thousand. A factor of two in
// variable count costs 25. Equal distances to opposite choices cancel.
fn nearest(input: &Features, centers: &[(Features, Choice)]) -> Choice {
    let mut best = RADIUS + 1;
    let mut choice = Choice::Default;
    for (x, mode) in centers {
        let mut d = input[0].abs_diff(x[0]) * 25;
        for i in 1..x.len() {
            d += input[i].abs_diff(x[i]);
        }
        if d < best {
            best = d;
            choice = *mode;
        } else if d == best && choice != *mode {
            choice = Choice::Default;
        }
    }
    choice
}

pub fn select(solver: &mut Solver, variables: i32) {
    let setting = solver.options.modeselect;
    if setting == 0 {
        return;
    }
    // The sample is borrowed. Never request a buffer or a second parse.
    let state = &solver.structure;
    let work = (LIMIT + CENTERS.len() * 13) as u64;
    let skip = if solver.options.stable != 1 {
        Some("forced")
    } else if solver.policy.on {
        Some("policy")
    } else if !state.buffering || state.lits.len() < LIMIT || state.clauses > 50_000_000 {
        Some("input")
    } else if solver.limited.ticks
        && solver
            .limits
            .ticks
            .saturating_sub(solver.statistics.work_clock())
            < work
    {
        Some("budget")
    } else {
        None
    };
    if let Some(reason) = skip {
        crate::print::message(solver, format_args!("modeselect skip={reason} work=0"));
        return;
    }
    let x = features(variables.max(0) as u32, state.clauses, &state.lits[..LIMIT]);
    let choice = nearest(&x, CENTERS);
    solver.statistics.ticks = solver.statistics.ticks.saturating_add(work);
    let (name, mode) = match choice {
        Choice::Default => ("default", 1),
        Choice::Focus => ("focus", 0),
        Choice::Stable => ("stable", 2),
    };
    let applied = setting == 1 && mode != 1;
    if applied {
        solver.options.stable = mode;
    }
    crate::print::message(
        solver,
        format_args!(
            "modeselect choice={name} applied={} work={work} features={x:?}",
            u8::from(applied)
        ),
    );
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn fractions_ignore_an_incomplete_last_clause() {
        let words = [1, 2, 0, -1, 2, -3, 0, -4, 0, 5, 6, 7];
        assert_eq!(
            features(8, 4, &words),
            [4, 333, 333, 333, 333, 333, 0, 333, 333, 666, 666, 500, 1000]
        );
        assert_eq!(features(0, 0, &[1; 10]), [0; 13]);
    }

    #[test]
    fn distance_cutoff_and_ties() {
        let mut x = [0; 13];
        let focus = ([0; 13], Choice::Focus);
        let mut stable = ([0; 13], Choice::Stable);
        stable.0[2] = 2 * RADIUS;
        x[2] = RADIUS;
        assert_eq!(nearest(&x, &[focus]), Choice::Focus);
        assert_eq!(nearest(&x, &[focus, stable]), Choice::Default);
        assert_eq!(nearest(&x, &[stable, focus]), Choice::Default);
        x[2] += 1;
        assert_eq!(nearest(&x, &[focus]), Choice::Default);
        assert_eq!(nearest(&x, &[focus, stable]), Choice::Stable);
    }
}
