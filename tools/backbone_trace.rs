// Private measurement build only. Use external numbers for events so a
// compaction of internal variables cannot change the meaning of a literal.
use crate::internal::Solver;
use std::fs::File;
use std::io::{BufWriter, Write};
use std::path::PathBuf;

#[derive(Default)]
pub struct Trace {
    pub file: Option<BufWriter<File>>,
    pub again: bool,
    pub negative: bool,
    probes: Option<BufWriter<File>>,
    point: usize,
    snapshot: Option<PathBuf>,
}

pub fn start(s: &mut Solver) {
    let Some(dir) = std::env::var_os("BACKBONE_LOG").map(PathBuf::from) else {
        return;
    };
    s.bb.file = Some(BufWriter::new(File::create(dir.join("events")).unwrap()));
    s.bb.again = std::env::var_os("BACKBONE_AGAIN").is_some();
    s.bb.negative = std::env::var_os("BACKBONE_NEGATIVE").is_some();
    if std::env::var_os("BACKBONE_TRIALS").is_some() {
        s.bb.probes = Some(BufWriter::new(File::create(dir.join("probes")).unwrap()));
    }
    if std::env::var_os("BACKBONE_SNAPSHOT").is_some() {
        s.bb.snapshot = Some(dir);
    }
    stage(s, "start");
}

pub fn stage(s: &mut Solver, name: &str) {
    let Some(f) = s.bb.file.as_mut() else { return };
    let t = &s.statistics;
    writeln!(
        f,
        "S {name} {} {} {} {} {} {} {} {} {} {} {}",
        t.conflicts,
        t.decisions,
        t.work_clock(),
        t.search_ticks,
        s.active,
        t.units,
        t.backbone_computations,
        t.backbone_ticks,
        t.backbone_probes,
        t.backbone_units,
        t.backbone_implied
    )
    .unwrap();
}

pub fn event(s: &mut Solver, kind: char, a: i32, b: i32) {
    if let Some(f) = s.bb.file.as_mut() {
        writeln!(
            f,
            "{kind} {a} {b} {} {}",
            s.statistics.conflicts,
            s.statistics.work_clock()
        )
        .unwrap();
    }
}

pub fn decision(s: &mut Solver) {
    if s.bb.file.is_none() {
        return;
    }
    let Some(&point) = [0, 1000, 2000, 5000, 10000].get(s.bb.point) else {
        return;
    };
    if s.statistics.conflicts < point {
        return;
    }
    s.bb.point += 1;
    stage(s, &format!("decision{point}"));
    if point == 1000 {
        if let Some(dir) = s.bb.snapshot.take() {
            crate::snapshot::snapshot(
                s,
                BufWriter::new(File::create(dir.join("held.cnf")).unwrap()),
            );
            let mut map = BufWriter::new(File::create(dir.join("external")).unwrap());
            for i in 0..s.vars as usize {
                writeln!(map, "{}", s.export_[i]).unwrap();
            }
            map.flush().unwrap();
        }
    }
    stage(s, "search");
}

pub fn tried(s: &mut Solver, probe: u32) {
    if s.statistics.backbone_computations == 1 && s.preprocessing && s.bb.probes.is_some() {
        let signed = crate::inline::export_literal(s, probe);
        writeln!(s.bb.probes.as_mut().unwrap(), "{signed}").unwrap();
    }
}

pub fn finish(s: &mut Solver) {
    if let Some(mut f) = s.bb.probes.take() {
        f.flush().unwrap();
    }
    stage(s, "end");
    if let Some(mut f) = s.bb.file.take() {
        f.flush().unwrap();
    }
}
