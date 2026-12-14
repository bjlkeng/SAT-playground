//! The experiment can use the two existing pure schedules or keep their
//! usual alternation. It must leave an explicit pure mode alone.
mod common;
use common::{assert_same_trajectory, run, run_shipped, Fixture};

fn sample(focus: bool) -> String {
    if focus {
        // Balanced signs in binary clauses, with a model 1=0, 2=1, 3=1.
        format!(
            "p cnf 512 20480\n{}",
            "1 2 0\n-1 -2 0\n-1 3 0\n-2 3 0\n".repeat(5120)
        )
    } else {
        // Positive and negative triples with a model in which 1 differs from 2.
        format!(
            "p cnf 10000 12000\n{}",
            "1 2 3 0\n-1 -2 -3 0\n".repeat(6000)
        )
    }
}

#[test]
fn the_choice_matches_the_explicit_schedule() {
    let fx = Fixture::new("mode-choice");
    let file = fx.path("input.cnf");
    for (focus, option, expected) in [
        (true, "--stable=0", "focus"),
        (false, "--stable=2", "stable"),
    ] {
        std::fs::write(&file, sample(focus)).unwrap();
        let baseline = run_shipped(&file, &[], &[]);
        let off = run_shipped(&file, &["--modeselect=0"], &[]);
        assert_same_trajectory(&off, &baseline, "off");
        assert!(!baseline.stdout.contains("c modeselect "));
        let selected = run_shipped(&file, &["--modeselect=1"], &[]);
        let explicit = run_shipped(&file, &[option], &[]);
        let observe = run_shipped(&file, &["--modeselect=2"], &[]);
        assert!(selected
            .stdout
            .contains(&format!("c modeselect choice={expected} applied=1")));
        assert!(observe
            .stdout
            .contains(&format!("c modeselect choice={expected} applied=0")));
        for (measured, reference) in [(&selected, &explicit), (&observe, &baseline)] {
            assert_eq!(measured.status, "SATISFIABLE");
            assert_eq!(measured.stats, reference.stats);
            let line = measured
                .stdout
                .lines()
                .find(|l| l.starts_with("c modeselect "))
                .unwrap();
            let work = line
                .split_whitespace()
                .find_map(|s| s.strip_prefix("work="))
                .unwrap()
                .parse::<u64>()
                .unwrap();
            assert!(work >= 32768);
            assert_eq!(measured.work(), reference.work() + work);
        }
    }
}

#[test]
fn the_predicted_mode_runs_during_search() {
    let fx = Fixture::new("mode-search");
    let file = fx.path("search.cnf");
    // Keep the sampled prefix unchanged. Append seven pigeons in six
    // holes on disjoint variables so that a model cannot end the run early.
    let var = |p: usize, h: usize| 4 + 6 * p + h;
    let mut clauses = Vec::new();
    for p in 0..7 {
        let row = (0..6).map(|h| var(p, h).to_string()).collect::<Vec<_>>();
        clauses.push(format!("{} 0\n", row.join(" ")));
    }
    for p in 0..7 {
        for q in 0..p {
            for h in 0..6 {
                clauses.push(format!("-{} -{} 0\n", var(p, h), var(q, h)));
            }
        }
    }
    for (focus, forced, name) in [
        (true, "--stable=0", "focused"),
        (false, "--stable=2", "stable"),
    ] {
        let prefix = sample(focus);
        let (header, body) = prefix.split_once('\n').unwrap();
        let (start, count) = header.rsplit_once(' ').unwrap();
        let total = count.parse::<usize>().unwrap() + clauses.len();
        std::fs::write(
            &file,
            format!("{start} {total}\n{body}{}", clauses.concat()),
        )
        .unwrap();
        // Buffer the clauses with the parity pass alone. Make the ordinary
        // alternating schedule switch at ten conflicts on both inputs.
        let solve = |option| {
            run(
                &file,
                &[
                    "-v",
                    "-v",
                    "--structparity=1",
                    "--preprocess=0",
                    "--lucky=0",
                    "--modeinit=10",
                    option,
                ],
                &[],
            )
        };
        let default = solve("--modeselect=0");
        let observe = solve("--modeselect=2");
        let select = solve("--modeselect=1");
        let explicit = solve(forced);
        assert!(select.stdout.contains(&format!("only {name} mode enabled")));
        assert!(observe
            .stdout
            .contains("switched to stable mode after 10 conflicts"));
        for (actual, reference) in [(&select, &explicit), (&observe, &default)] {
            assert_eq!(actual.status, "UNSATISFIABLE");
            assert!(actual.stats["decisions"] > 0 && actual.stats["conflicts"] > 10);
            assert_eq!(actual.stats, reference.stats);
            assert_eq!(actual.work(), reference.work() + 32_989);
        }
    }
}

#[test]
fn respect_forced_modes_and_missing_input_buffers() {
    let fx = Fixture::new("mode-forced");
    let file = fx.path("input.cnf");
    std::fs::write(&file, sample(false)).unwrap();
    for option in ["--stable=0", "--stable=2"] {
        let plain = run_shipped(&file, &[option], &[]);
        let on = run_shipped(&file, &["--modeselect=1", option], &[]);
        assert_same_trajectory(&plain, &on, option);
        assert!(on.stdout.contains("c modeselect skip=forced"));
    }
    let stock = run(&file, &[], &[]);
    let no_buffer = run(&file, &["--modeselect=1"], &[]);
    assert_same_trajectory(&stock, &no_buffer, "no buffer");
    assert!(no_buffer.stdout.contains("c modeselect skip=input"));
    let budget = [("SAT_LIMIT_TICKS", "1")];
    let short = run_shipped(&file, &["--modeselect=1"], &budget);
    assert!(short.stdout.contains("c modeselect skip=budget"));
}
