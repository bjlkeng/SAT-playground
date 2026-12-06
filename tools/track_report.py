#!/usr/bin/env python3
"""A prior year's main track: our run beside the competition's own results.

Written for the 2024 main track (2026-11-30; solver README, "The 2024 main
track: where the next gains are"), and since 2026-12-05 for the 2023 track too:
`--year 2023` before the step's name (2024 when it is left out).  Three steps:

  track_report.py suite OUT_DIR
      The track as a suite folder for tools/feature_ablation.py: one link an
      instance and OUT_DIR/suite.tsv (hash, GBD's family and result, tracks,
      where the file is).  Reads benchmarks/rl/prior_tracks.tsv
      (tools/fetch_prior_tracks.py).  Of the track's 400 instances, those that
      are in the 2026 holdout by hash or by isomorphism were never fetched and
      are left out.  An instance that is in the 2025 suite is linked from
      there, by its hash or, when 2025 holds the same formula with its
      variables renamed (GBD's isomorphism hash), by that twin.

  track_report.py fetch OUT_DIR
      The competition's public tables into OUT_DIR: detailed_main.csv (every
      main-track solver's time on every instance at 5,000 s; 10000 means not
      solved), detailed_parallel.csv, and meta.csv (the organisers' family
      names).  From https://satcompetition.github.io/YEAR/downloads/.  The
      2023 archive names its files another way and writes its family table
      with commas; they are stored here under the 2024 names and layout, so
      the report reads one form.

  track_report.py report RUN_DIR --suite DIR --competition DIR [--table T]
      RUN_DIR is the harness's run folder with the arms `default` and `stock`
      (the stock path: the structure passes and engines off).  While the run
      is going this reads the kept lines, which are appended as runs end.
      Prints the solved counts, the instances only one arm solves, a table by
      family, the unsolved instances by what the competition's solvers did
      with them, and where the solved time goes.  --table writes one line an
      instance.

  track_report.py classes --table T --results2025 RESULTS.TSV [--out O] [--list]
      The instances the shipped solver leaves unsolved on the 2024 track (T)
      and on the 2025 suite (a run's results.tsv), each put into a class by
      its name (CLASS_RULES), and the count of each class by year.

  track_report.py selftest
      The report's rules on a made-up run: an answer with a failed check is
      not a solve, a run of two seeds is refused, an instance that stands in
      under another file's name is matched.

An answer counts as solved by the rules of tools/as_report.py: a failed check,
a missing proof or an exit that is no answer makes it BAD, and it then costs
what an unsolved instance costs.  The report takes one seed an arm.

The 2026 holdout is never read.  The competition's tables hold rows for the
track's instances that are also in the holdout; every step here skips them,
so nothing about them is read, counted or printed.
"""
import argparse
import collections
import csv
import glob
import io
import os
import re
import sqlite3
import sys
import urllib.request
import zipfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import as_report  # noqa: E402  (the rules for what a run is: solved, bad, timeout, memory, early)
SOLVED = ("SATISFIABLE", "UNSATISFIABLE")
# What differs by year: the kissat that ran in that competition (the reference the unsolved
# instances are sorted by), and how the public tables are packed.  `archive` holds the tables;
# `tables` maps a file in it to the name it gets here; `meta` is the family table, either a file
# of its own beside the archive (2024: lines "hash filename family author", space separated) or a
# file inside the archive (2023: a CSV "hash,author,family,filename").
YEARS = {
    2024: {"kissat": "kissat-sc2024", "archive": "detailed_results.zip",
           "tables": {"detailed_main.csv": "detailed_main.csv", "detailed_parallel.csv": "detailed_parallel.csv"},
           "meta": ("beside", "meta.csv")},
    2023: {"kissat": "kissat-3.1.0", "archive": "sc2023-detailed-results.zip",
           "tables": {"results_main_detailed.csv": "detailed_main.csv",
                      "results_parallel_detailed.csv": "detailed_parallel.csv"},
           "meta": ("inside", "bench_meta.csv")},
}


def set_year(year):
    """The year the steps work on: the track's name in GBD, the competition's reference kissat and
    the column of the table that holds its time (kissat_sc2024_s for 2024, as before)."""
    global YEAR, TRACK, DOWNLOADS, KISSAT, KCOL
    if year not in YEARS:
        sys.exit(f"no settings for the year {year}: known are {sorted(YEARS)}")
    YEAR = year
    TRACK = f"main_{YEAR}"
    DOWNLOADS = f"https://satcompetition.github.io/{YEAR}/downloads/"
    KISSAT = YEARS[YEAR]["kissat"]
    KCOL = re.sub(r"\W", "_", KISSAT) + "_s"


set_year(2024)
LIMIT = 5000.0          # the competition's time limit; its tables write 10000 for "not solved"
OURS = 1800.0           # the time limit of our runs: where the competition's times are cut for the
                        # comparison, and the limit of a run whose rows record none (a kept.tsv)


# --------------------------------------------------------------------- suite

def cmd_suite(a):
    out = a.out
    os.makedirs(out, exist_ok=True)
    rows = list(csv.DictReader(open(f"{ROOT}/benchmarks/rl/prior_tracks.tsv"), delimiter="\t"))
    rows = [r for r in rows if TRACK in r["tracks"].split(",")]
    if len(rows) != 400:
        sys.exit(f"expected the track's 400 instances in prior_tracks.tsv, found {len(rows)}")
    db = sqlite3.connect(f"file:{ROOT}/benchmarks/gbd/meta.db?mode=ro", uri=True)
    in25 = {h for (h,) in db.execute("select hash from track where value='main_2025'")}
    table = []
    left_out = 0
    for r in rows:
        status = r["status"]
        if status == "fetched":
            src = os.path.join(ROOT, r["file"])
        elif status == "in-2025":
            hits = glob.glob(f"{ROOT}/benchmarks/sat-comp-2025/{r['hash']}-*.cnf.xz")
            if not hits:
                (iso,) = db.execute("select isohash from features where hash=?", (r["hash"],)).fetchone()
                twins = [h for (h,) in db.execute("select hash from features where isohash=?", (iso,))
                         if h in in25]
                if not iso or not twins:
                    sys.exit(f"{r['hash']}: marked as in the 2025 suite, but no file and no twin there")
                hits = [p for h in twins for p in glob.glob(f"{ROOT}/benchmarks/sat-comp-2025/{h}-*.cnf.xz")]
                status = "renamed-in-2025"
            if len(hits) != 1:
                sys.exit(f"{r['hash']}: {len(hits)} files in the 2025 suite")
            src = hits[0]
        elif status.startswith("dropped-2026"):
            left_out += 1
            continue
        else:
            sys.exit(f"{r['hash']}: status {status!r} in prior_tracks.tsv")
        if "sat-comp-2026" in src or not os.path.isfile(src):
            sys.exit(f"{r['hash']}: cannot use {src}")
        dst = os.path.join(out, os.path.basename(src))
        if not os.path.lexists(dst):
            os.symlink(src, dst)
        table.append((r["hash"], r["family"], r["result"], r["tracks"], status, os.path.relpath(src, ROOT)))
    with open(os.path.join(out, "suite.tsv"), "w") as f:
        f.write("hash\tfamily\tresult\ttracks\tstatus\tfile\n")
        for t in sorted(table):
            f.write("\t".join(t) + "\n")
    print(f"{len(table)} instances linked into {out}; {left_out} left out (2026 holdout)")


# --------------------------------------------------------------------- fetch

def cmd_fetch(a):
    os.makedirs(a.out, exist_ok=True)

    def get(name):
        req = urllib.request.Request(DOWNLOADS + name, headers={"User-Agent": "track_report"})
        with urllib.request.urlopen(req, timeout=120) as r:
            return r.read()

    y = YEARS[YEAR]
    where, meta_name = y["meta"]
    z = zipfile.ZipFile(io.BytesIO(get(y["archive"])))
    names = {info.filename for info in z.infolist()}
    for name in names:
        if os.path.basename(name) != name or not name.endswith(".csv"):
            sys.exit(f"unexpected file in {y['archive']}: {name!r}")
    wanted = list(y["tables"]) + ([meta_name] if where == "inside" else [])
    missing = [n for n in wanted if n not in names]
    if missing:
        sys.exit(f"{y['archive']} has no {missing}")
    for name, local in y["tables"].items():
        data = z.read(name)
        with open(os.path.join(a.out, local), "wb") as f:
            f.write(data)
        print(f"{local} (the archive's {name}): {len(data)} bytes")
    meta = get(meta_name).decode() if where == "beside" else meta_lines(z.read(meta_name).decode())
    with open(os.path.join(a.out, "meta.csv"), "w") as f:
        f.write(meta)
    print(f"meta.csv and the tables are in {a.out}")


def meta_lines(text):
    """The 2023 family table (a CSV: hash,author,family,filename) as the 2024 one: a head line and
    then "hash filename family author", space separated.  A field with a space would shift the
    columns of that layout, so it is refused."""
    out = ["hash filename family author"]
    for r in csv.DictReader(io.StringIO(text)):
        fields = [r["hash"], r["filename"], r["family"], r["author"]]
        if any(" " in x or not x for x in fields):
            sys.exit(f"the family table has an empty field or one with a space: {fields}")
        out.append(" ".join(fields))
    return "\n".join(out) + "\n"


# -------------------------------------------------------------------- report

def load_suite(d):
    return {r["hash"]: r for r in csv.DictReader(open(os.path.join(d, "suite.tsv")), delimiter="\t")}


def load_competition(d, suite):
    main = [r for r in csv.DictReader(open(os.path.join(d, "detailed_main.csv"))) if r["hash"] in suite]
    solvers = [k for k in main[0] if k not in ("hash", "vresult")]
    comp = {r["hash"]: {s: float(r[s]) for s in solvers if float(r[s]) < LIMIT} for r in main}
    par = {}
    npar = 0
    for r in csv.DictReader(open(os.path.join(d, "detailed_parallel.csv"))):
        names = [s for s in r if s not in ("hash", "result", "aresult")]    # the answer column: 2024, 2023
        npar = len(names)
        if r["hash"] in suite:
            par[r["hash"]] = sum(1 for s in names if float(r[s]) < LIMIT)
    meta = {}
    for line in open(os.path.join(d, "meta.csv")).read().splitlines()[1:]:
        p = line.split(" ")
        if p[0] in suite:
            meta[p[0]] = (p[1], p[2])
    missing = [h for h in suite if h not in comp or h not in meta]
    if missing:
        sys.exit(f"{len(missing)} suite instances are not in the competition's tables, e.g. {missing[0]}")
    return solvers, comp, par, meta, npar


def read_rows(path):
    """(instance -> row, live) of a results.tsv, or of the kept.tsv of a run still going (live:
    such rows carry no exit note, so an answer that an exit made void still reads as solved).
    One seed an instance, each row with `status`: the answer when it counts, else TIMEOUT, MEMORY, EARLY or
    BAD (an answer with a failed check, without a proof, or with an exit that is no answer).
    The rules are tools/as_report.py's."""
    rows, live = as_report.read_arm(path)
    out = {}
    for (inst, seed), r in rows.items():
        if inst in out:
            sys.exit(f"{path}: {inst} has more than one seed; this report takes one seed an arm "
                     "(read a run of several seeds with tools/as_report.py)")
        if not r["limit"]:
            r["limit"] = str(OURS)
        k = as_report.kind(r)
        r["status"] = r["result"] if k == "solved" else k.upper()
        r["seed"] = seed
        r["lines"] = []
        r["clock"] = {}
        out[inst] = r
    return out, live


def load_arm(run, arm):
    """(instance (the file's name without .cnf.xz) -> row (read_rows) with its kept lines, live)."""
    res = os.path.join(run, arm, "results.tsv")
    kept = os.path.join(run, arm, "kept.tsv")
    if not os.path.exists(res) and not os.path.exists(kept):
        return {}, True             # a run still going: this arm has no finished run yet
    out, live = read_rows(res if os.path.exists(res) else kept)
    if os.path.exists(kept):
        for line in open(kept, errors="replace"):
            p = line.rstrip("\n").split("\t", 5)
            if len(p) < 6 or p[0] not in out or out[p[0]]["seed"] != p[1]:
                continue
            out[p[0]]["lines"].append(p[5])
    for d in out.values():
        for ln in d["lines"]:
            if ln.startswith("c workclock "):
                d["clock"] = dict(x.split("=", 1) for x in ln.split()[2:] if "=" in x)
                if d["work"] in ("", "NA"):
                    d["work"] = d["clock"].get("work", "")
            elif ln.startswith("c conflicts:") and d["conflicts"] in ("", "NA"):
                d["conflicts"] = ln.split()[2]
    return out, live


IDLE = re.compile(r"(no |nothing|not |none|skipped|declined|off\b)")


def passes_fired(lines):
    """Short names of the steps that did something, from the kept lines."""
    fired = []
    for ln in lines:
        if ln.startswith("c structure pass off"):
            fired.append("structure-off(" + ln.split(": ", 1)[-1].strip() + ")")
        elif ln.startswith("c structure pass: "):
            body = ln[len("c structure pass: "):]
            m = re.match(r"([a-z/ -]+): (.*)", body)
            if m:
                if not IDLE.match(m.group(2)):
                    fired.append(m.group(1).strip().replace(" ", "-"))
            else:
                m = re.match(r"(\d+) derived clauses?\b", body)       # "1 derived clause (1 unit), ..."
                if m and int(m.group(1)):
                    fired.append(f"derived={m.group(1)}" + (",refuted" if "refuted" in body else ""))
        elif ln.startswith("c parity engine on"):
            fired.append("gauss")
        elif ln.startswith("c parity engine: the XOR system is inconsistent"):
            fired.append("gauss:inconsistent")      # refuted before the search, by elimination alone
        elif ln.startswith("c freewalk "):
            m = re.search(r"status=(\S+)", ln)
            if m and m.group(1) in ("found", "walked"):
                fired.append("freewalk:" + m.group(1))
        elif ln.startswith("c control ctlsplit=1"):
            m = re.search(r"status=(\S+)", ln)
            if m and m.group(1) not in ("no-vars", "no-formula"):
                fired.append("split:" + m.group(1))
        elif ln.startswith("c card "):
            m = re.search(r"cards=(\d+)", ln)
            if m and int(m.group(1)):
                fired.append(f"card={m.group(1)}")
    return fired


def arith_line(lines):
    for ln in lines:
        if ln.startswith("c structure pass: arithmetic: "):
            return ln[len("c structure pass: arithmetic: "):]
    return ""


def write_table(path, rows):
    """One line a row; an empty field is written as NA, so no line ends in a tab."""
    with open(path, "w", newline="") as f:
        names = [k for k in rows[0] if not k.startswith("_")]
        w = csv.DictWriter(f, fieldnames=names, delimiter="\t", lineterminator="\n")
        w.writeheader()
        for r in rows:
            w.writerow({k: (r[k] if r[k] != "" else "NA") for k in names})


def comp_class(times):
    tk = times.get(KISSAT)
    if tk is not None and tk < OURS:
        return "kissat<1800"
    if tk is not None:
        return "kissat1800-5000"
    return "another" if times else "none"


def shares(clock):
    """A run's search and probing ticks against all its ticks.  The solver counts the two
    by its own rules and they can add up to a little more than the total."""
    try:
        ticks = float(clock["ticks"])
        if ticks <= 0:
            return ""
        search = float(clock.get("search_ticks", 0)) / ticks
        probing = float(clock.get("probing_ticks", 0)) / ticks
    except (KeyError, ValueError):
        return ""
    return f"search {search:.0%} probing {probing:.0%}"


def cmd_report(a):
    suite = load_suite(a.suite)
    solvers, comp, par, meta, npar = load_competition(a.competition, suite)
    loaded = {arm: load_arm(a.run, arm) for arm in ("default", "stock")}
    arms = {arm: loaded[arm][0] for arm in loaded}
    live = [arm for arm in loaded if loaded[arm][1]]
    if live:
        if a.table:
            sys.exit(f"the run is still going ({', '.join(live)} has no results.tsv yet): "
                     "the table is written from an ended run only")
        print(f"PROVISIONAL: {', '.join(live)} read from the kept lines of a run still going. They carry no "
              "exit notes, so an answer that an exit made void still counts here; read the ended run.")
    rows = []
    for h, s in sorted(suite.items()):
        name, family = meta[h]
        # The run names an instance by its file, and a formula that stands in for its
        # renamed twin of 2025 has that twin's hash in its file name.
        stem = os.path.basename(s["file"])[:-len(".cnf.xz")]
        d = arms["default"].get(stem)
        k = arms["stock"].get(stem)
        times = comp[h]
        best = min(times.items(), key=lambda x: x[1]) if times else ("", 0.0)
        rows.append({
            "hash": h, "name": name.replace(".cnf.xz", ""), "family": family, "gbd_family": s["family"],
            "gbd_result": s["result"], "tracks": s["tracks"], "source": s["status"],
            "comp_class": comp_class(times), "comp_solvers": len(times), "comp_parallel": par.get(h, 0),
            KCOL: f"{times[KISSAT]:.0f}" if KISSAT in times else "",
            "comp_best": best[0], "comp_best_s": f"{best[1]:.0f}" if times else "",
            "_default_limit": float(d["limit"]) if d else OURS, "_stock_limit": float(k["limit"]) if k else OURS,
            "default": d["status"] if d else "", "default_s": f"{d['time']:.1f}" if d else "",
            "default_verified": d["verified"] if d else "", "default_work": d["work"] if d else "",
            "default_conflicts": d["conflicts"] if d else "",
            "stock": k["status"] if k else "", "stock_s": f"{k['time']:.1f}" if k else "",
            "stock_verified": k["verified"] if k else "", "stock_work": k["work"] if k else "",
            "stock_conflicts": k["conflicts"] if k else "",
            "fired": " ".join(passes_fired(d["lines"])) if d else "",
            "arithmetic": arith_line(d["lines"]) if d else "",
            "default_shares": shares(d["clock"]) if d else "",
        })
    if a.table:
        write_table(a.table, rows)
    done = [r for r in rows if r["default"] and r["stock"]]
    print(f"instances {len(rows)}; both arms ended on {len(done)}")
    for arm in ("default", "stock"):
        c = collections.Counter(r[arm] for r in rows if r[arm])
        ver = collections.Counter(r[arm + "_verified"] for r in rows if r[arm] in SOLVED)
        t = sum(float(r[arm + "_s"]) if r[arm] in SOLVED else 2 * r[f"_{arm}_limit"] for r in done)
        print(f"  {arm:8s} " + ", ".join(f"{k} {v}" for k, v in sorted(c.items()))
              + f" | checks {dict(ver)} | wall PAR-2 over the {len(done)}: {t:.0f}")
    both = [r for r in done if r["default"] in SOLVED and r["stock"] in SOLVED]
    od = [r for r in done if r["default"] in SOLVED and r["stock"] not in SOLVED]
    os_ = [r for r in done if r["stock"] in SOLVED and r["default"] not in SOLVED]
    contra = [r for r in both if r["default"] != r["stock"]]
    wrong = [(r["name"], arm) for r in rows for arm in ("default", "stock")
             if r[arm] in SOLVED and r["gbd_result"] in ("sat", "unsat")
             and r[arm][:3].lower() != r["gbd_result"][:3]]
    print(f"  solved by both {len(both)}; only default {len(od)}; only stock {len(os_)}; "
          f"contradictions {len(contra)}; answers against GBD's {len(wrong)} {wrong if wrong else ''}")
    n18 ={s: sum(1 for h in suite if comp[h].get(s, LIMIT) < OURS) for s in solvers}
    n50 = {s: sum(1 for h in suite if s in comp[h]) for s in solvers}
    print("  the competition's solvers on these instances (their machines; solved within 1,800 s, within 5,000 s): "
          + ", ".join(f"{s} {n18[s]}/{n50[s]}" for s in sorted(solvers, key=lambda s: -n50[s])[:6])
          + f"; any of the {len(solvers)}: {sum(1 for h in suite if comp[h])}")

    def line(r, arm):
        return (f"  {r['family']:28s} {r['name'][:52]:52s} {r[arm][:5]} {float(r[arm + '_s']):7.1f} s  "
                f"[{r['fired']}]  comp: {r['comp_class']}")

    print("\nonly default:")
    for r in sorted(od, key=lambda r: (r["family"], r["name"])):
        print(line(r, "default"))
    print("\nonly stock:")
    for r in sorted(os_, key=lambda r: (r["family"], r["name"])):
        print(line(r, "stock"))

    print(f"\nby family (the organisers' names): instances, solved by default, by stock, by {KISSAT} "
          f"at 5,000 s, by any of the {len(solvers)}; default's unsolved that a main-track solver solved; "
          "default's solved time in s")
    fam = collections.defaultdict(list)
    for r in done:
        fam[r["family"]].append(r)
    for f, l in sorted(fam.items(), key=lambda x: (-len(x[1]), x[0])):
        nd = sum(r["default"] in SOLVED for r in l)
        ns = sum(r["stock"] in SOLVED for r in l)
        nk = sum(bool(r[KCOL]) for r in l)
        nv = sum(r["comp_solvers"] > 0 for r in l)
        reach = sum(r["default"] not in SOLVED and r["comp_solvers"] > 0 for r in l)
        t = sum(float(r["default_s"]) for r in l if r["default"] in SOLVED)
        print(f"  {f:34s} {len(l):3d}  {nd:3d} {ns:3d} {nk:3d} {nv:3d}   {reach or '':>3}  {t:8.0f}")

    print("\ndefault's unsolved, by what the competition's solvers did:")
    uns = [r for r in done if r["default"] not in SOLVED]
    for cls in ("kissat<1800", "kissat1800-5000", "another", "none"):
        l = [r for r in uns if r["comp_class"] == cls]
        print(f" {cls}: {len(l)}")
        for r in sorted(l, key=lambda r: (r["family"], r["name"])):
            print(f"    {r['family']:26s} {r['name'][:50]:50s} gbd {r['gbd_result']:7s} "
                  f"default {r['default'][:7]:7s} stock {r['stock'][:5]:5s} "
                  f"kissat {r[KCOL] or '-':>5s}  best {r['comp_best']}:{r['comp_best_s']}  "
                  f"({r['comp_solvers']}/{len(solvers)}, par {r['comp_parallel']}/{npar}) [{r['fired']}] "
                  f"{r['default_shares']}")

    print(f"\nsolved by default but not by {KISSAT} in the competition's 5,000 s:")
    for r in sorted((r for r in done if r["default"] in SOLVED and not r[KCOL]),
                    key=lambda r: (r["family"], r["name"])):
        print(f"    {r['family']:26s} {r['name'][:50]:50s} {r['default'][:5]} {float(r['default_s']):7.1f} s "
              f"stock {r['stock'][:5]:5s} best {r['comp_best'] or '-'}:{r['comp_best_s']} "
              f"({r['comp_solvers']}/{len(solvers)}) [{r['fired']}]")


# ------------------------------------------------------------------- classes

# The classes the unsolved instances of 2024 and 2025 fall into, by name.  The
# first rule that matches decides; an instance no rule names is `other` when its
# answer is not known to be SAT, and `a model exists` when it is.  A known
# answer is never overridden by a name: the class NO_MODEL is not given to an
# instance GBD knows to have a model, nor `a model exists` to one it knows to
# have none.
NO_MODEL = "crafted or puzzle, no model"
CLASS_RULES = [
    ("scheduling with counts", r"^(pcmax-|Break_|ITC2021_|worker_|j30\d\d_|SC25_Timetable)"),
    ("independent sets", r"^1-(ET|ZC|TC|DC)-"),
    ("multiplier check, Karatsuba", r"^lec_mult_(.vK|Kv.)_"),
    ("polynomial multiplication", r"^(mp1-)?Nb\d+T\d+$"),
    ("argumentation", r"(\.apx_|^st_\d+_|^stb_\d+|^af-synthesis)"),
    ("bit-vector arithmetic", r"(^mulhs|^bvsub|smt2|^hhyp_)"),
    ("planning", r"^(sokoban|openstacks)"),
    ("model checking", r"(^g2-hwmcc|^g2-T\d|^2dlx_|^valves-gates)"),
    (NO_MODEL, r"(^bphp_|^urqh|mis-\d+\.debugged|^sgen1-unsat|^Schur_|^VanDerWaerden_2-3-14|"
                                    r"^Dodecahedron|^SGI_|^FmlaEquivChain|^REGRandom|^oddball_\d+_\d_ttf|"
                                    r"^lockchart-group3|^sudoku-N30|^baseballcover|^ncc_none)"),
]


def class_of(name, gbd_result):
    for cls, pat in CLASS_RULES:
        if re.search(pat, name) and not (cls == NO_MODEL and gbd_result == "sat"):
            return cls
    if gbd_result == "sat":
        return "a model exists"
    if re.search(r"(^oddball_|^lockchart-group|^bp4_)", name):       # the puzzle families of 2025
        return NO_MODEL if gbd_result == "unsat" else "a model exists"
    return "other"


def cmd_classes(a):
    out = []
    for r in csv.DictReader(open(a.table), delimiter="\t"):
        if r["default"] not in ("", "NA") and r["default"] not in SOLVED:
            name = r["name"].replace(".sanitized", "").replace(".normalised", "")
            out.append({"year": "2024", "name": r["name"], "family": r["family"],
                        "gbd_result": r["gbd_result"], "class": class_of(name, r["gbd_result"]),
                        "competition": r["comp_class"], "competition_solvers": r["comp_solvers"],
                        "competition_parallel": r["comp_parallel"]})
    fam = {r["stem"]: r["family"] for r in csv.DictReader(open(f"{ROOT}/benchmarks/rl/families.tsv"), delimiter="\t")
           if r["suite"] == "sat-comp-2025"}
    db = sqlite3.connect(f"file:{ROOT}/benchmarks/gbd/meta.db?mode=ro", uri=True)
    gbd = dict(db.execute("select hash, result from features"))
    rows2025, live = read_rows(a.results2025)
    if live:
        sys.exit(f"{a.results2025} is the kept file of a run still going; the classes are made from an ended run")
    for inst, r in rows2025.items():
        if r["status"] not in SOLVED:
            h, name = inst.split("-", 1)
            res = gbd.get(h, "unknown")
            short = name.replace(".sanitized", "").replace(".normalised", "")
            out.append({"year": "2025", "name": name, "family": fam.get(inst, ""),
                        "gbd_result": res, "class": class_of(short, res),
                        "competition": "", "competition_solvers": "", "competition_parallel": ""})
    out.sort(key=lambda r: (r["class"], r["year"], r["name"]))
    if a.out:
        write_table(a.out, out)
    n = collections.Counter((r["class"], r["year"]) for r in out)
    res = collections.Counter((r["class"], r["gbd_result"]) for r in out)
    reach = collections.Counter(r["class"] for r in out if r["year"] == "2024" and r["competition"] != "none")
    classes = sorted({r["class"] for r in out}, key=lambda c: -(n[(c, "2024")] + n[(c, "2025")]))
    print(f"{'class':30s} 2024 2025 both | known SAT, UNSAT, not known | of 2024's: solved by a competition solver in 5,000 s")
    for c in classes:
        print(f"{c:30s} {n[(c, '2024')]:4d} {n[(c, '2025')]:4d} {n[(c, '2024')] + n[(c, '2025')]:4d} | "
              f"{res[(c, 'sat')]:3d} {res[(c, 'unsat')]:3d} {res[(c, 'unknown')]:3d} | {reach[c]:3d}")
    print(f"{'all':30s} {sum(v for (c, y), v in n.items() if y == '2024'):4d} "
          f"{sum(v for (c, y), v in n.items() if y == '2025'):4d} {len(out):4d}")
    if a.list:
        for c in classes:
            print(f"\n{c}:")
            for r in out:
                if r["class"] == c:
                    print(f"  {r['year']} {r['name'][:60]:60s} {r['gbd_result']:7s} {r['competition']}")


# ------------------------------------------------------------------ selftest

def cmd_selftest(a):
    """The report's own rules on a made-up run of four instances."""
    import contextlib
    import tempfile
    set_year(2024)              # the made-up run below is a 2024 one, whatever --year was given
    head = "config\tinstance\tseed\tresult\ttime_s\tconflicts\tpropagations\tdecisions\ttimeout\tverified\tticks\teliminate_resolutions\twork\tnote\n"

    def row(arm, inst, result, secs, verified, seed="0", note="", limit=1800):
        return f"{arm}\t{inst}\t{seed}\t{result}\t{secs}\t5\t5\t5\t{limit}\t{verified}\t9\t0\t9\t{note}\n"

    with tempfile.TemporaryDirectory() as d:
        suite, comp, run = f"{d}/suite", f"{d}/comp", f"{d}/run"
        for x in (suite, comp, f"{run}/default", f"{run}/stock"):
            os.makedirs(x)
        # h4 stands in under another file's name, as a renamed twin of 2025 does
        files = {"h1": "h1-a", "h2": "h2-b", "h3": "h3-c", "h4": "twin-d"}
        with open(f"{suite}/suite.tsv", "w") as f:
            f.write("hash\tfamily\tresult\ttracks\tstatus\tfile\n")
            for h, stem in files.items():
                f.write(f"{h}\tfam\tsat\tmain_2024\tfetched\tbenchmarks/x/{stem}.cnf.xz\n")
        with open(f"{comp}/detailed_main.csv", "w") as f:
            f.write("hash,kissat-sc2024,other,vresult\n")
            f.write("h1,10.0,20.0,sat\nh2,10000.0,30.0,sat\nh3,10000.0,10000.0,unknown\nh4,2000.0,10000.0,sat\n")
            f.write("hx,1.0,1.0,sat\n")            # an instance outside the suite: never counted
        with open(f"{comp}/detailed_parallel.csv", "w") as f:
            f.write("hash,p1,result\nh1,5.0,sat\nh2,10000.0,unknown\nh3,7.0,sat\nh4,10000.0,unknown\n")
        with open(f"{comp}/meta.csv", "w") as f:
            f.write("hash filename family author\n" + "".join(f"{h} {s[3:] if s[0] == 'h' else 'd'}.cnf.xz fam who\n"
                                                             for h, s in files.items()))
        with open(f"{run}/default/results.tsv", "w") as f:
            f.write(head + row("default", "h1-a", "SATISFIABLE", 1.0, "ok")
                    + row("default", "h2-b", "SATISFIABLE", 1.0, "FAIL")        # a failed check is no solve
                    # a status line and then an exit that is no answer: no solve either
                    + row("default", "h3-c", "SATISFIABLE", 2.0, "ok", note="exit rc=-11 after the status line")
                    + row("default", "twin-d", "SATISFIABLE", 3.0, "ok"))
        with open(f"{run}/stock/results.tsv", "w") as f:
            f.write(head + row("stock", "h1-a", "SATISFIABLE", 2.0, "ok")
                    + row("stock", "h2-b", "TIMEOUT", 1800.0, "NA")
                    + row("stock", "h3-c", "TIMEOUT", 40.0, "NA", limit=40)    # a run with its own limit
                    + row("stock", "twin-d", "TIMEOUT", 1800.0, "NA"))
        table = f"{d}/table.tsv"
        args = argparse.Namespace(run=run, suite=suite, competition=comp, table=table)
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            cmd_report(args)
        rows = {r["hash"]: r for r in csv.DictReader(open(table), delimiter="\t")}
        assert set(rows) == set(files), rows.keys()
        assert rows["h1"]["default"] == "SATISFIABLE" and rows["h2"]["default"] == "BAD", rows["h2"]
        assert rows["h3"]["default"] not in SOLVED, rows["h3"]
        assert rows["h4"]["default"] == "SATISFIABLE" and rows["h4"]["stock"] == "TIMEOUT", rows["h4"]
        assert rows["h4"]["comp_class"] == "kissat1800-5000" and rows["h3"]["comp_class"] == "none"
        assert rows["h2"]["comp_class"] == "another" and rows["h1"]["comp_class"] == "kissat<1800"
        text = buf.getvalue()
        assert "solved by both 1; only default 1; only stock 0" in text, text
        assert f"wall PAR-2 over the 4: {1.0 + 3600 + 3600 + 3.0:.0f}" in text, text
        assert f"wall PAR-2 over the 4: {2.0 + 3600 + 80 + 3600:.0f}" in text, text
        # an arm that has no finished run yet is empty, not an error
        os.rename(f"{run}/stock/results.tsv", f"{d}/stock.tsv")
        early = io.StringIO()
        with contextlib.redirect_stdout(early):
            cmd_report(argparse.Namespace(run=run, suite=suite, competition=comp, table=None))
        assert "both arms ended on 0" in early.getvalue(), early.getvalue()
        assert early.getvalue().startswith("PROVISIONAL: stock"), early.getvalue()
        try:
            cmd_report(args)
        except SystemExit as e:
            assert "ended run only" in str(e), e
        else:
            raise AssertionError("a table was written from a run still going")
        os.rename(f"{d}/stock.tsv", f"{run}/stock/results.tsv")
        assert not any(ln.endswith("\t") for ln in open(table).read().splitlines())
        # two seeds of one instance in an arm: refused, not mixed
        with open(f"{run}/default/results.tsv", "a") as f:
            f.write(row("default", "h1-a", "TIMEOUT", 1800.0, "NA", seed="1"))
        try:
            with contextlib.redirect_stdout(io.StringIO()):
                cmd_report(args)
        except SystemExit as e:
            assert "more than one seed" in str(e), e
        else:
            raise AssertionError("a run of two seeds was read as one")
    # the 2023 family table comes out in the 2024 layout, and a field with a space is refused
    assert meta_lines("hash,author,family,filename\nh1,who,fam,a.cnf.xz\n") == \
        "hash filename family author\nh1 a.cnf.xz fam who\n"
    try:
        meta_lines("hash,author,family,filename\nh1,who,my fam,a.cnf.xz\n")
    except SystemExit as e:
        assert "space" in str(e), e
    else:
        raise AssertionError("a family with a space was taken")
    set_year(2023)
    assert (TRACK, KISSAT, KCOL) == ("main_2023", "kissat-3.1.0", "kissat_3_1_0_s"), (TRACK, KISSAT, KCOL)
    set_year(2024)
    assert (TRACK, KISSAT, KCOL) == ("main_2024", "kissat-sc2024", "kissat_sc2024_s"), (TRACK, KISSAT, KCOL)
    assert passes_fired(["c structure pass: 1 derived clause (1 unit), refuted, work 5K"]) == ["derived=1,refuted"]
    assert passes_fired(["c structure pass: 48 derived clauses (48 units), equisatisfiable extension, work 3K",
                         "c structure pass: points: no point symmetry, work 2K"]) == ["derived=48"]
    assert passes_fired(["c structure pass: 0 derived clauses, work 3K"]) == []
    assert passes_fired(["c parity engine: 127 XOR constraints in the input, the matrix is built after preprocessing",
                         "c parity engine: the XOR system is inconsistent"]) == ["gauss:inconsistent"]
    assert class_of("pcmax-scheduling-m12-8049-55035-SAT", "sat") == "scheduling with counts"
    assert class_of("lec_mult_CvK_12x12", "unsat") == "multiplier check, Karatsuba"
    assert class_of("lec_mult_CvW_12x12", "unsat") == "other"
    assert class_of("oddball_51_5_tto_zp", "unknown") == "a model exists"
    assert class_of("oddball_29_4_ttf", "unsat") == NO_MODEL
    assert class_of("oddball_112_5_ttf", "sat") == "a model exists"       # the name does not override
    assert class_of("bp4_CSO_AM_IXA_LP", "unsat") == NO_MODEL             # nor here
    assert class_of("bp4_TCO_CSO_ZR", "sat") == "a model exists"
    print("selftest ok")


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--year", type=int, default=2024, help="the track's year (2023 or 2024; 2024 when left out)")
    sub = ap.add_subparsers(dest="cmd", required=True)
    p = sub.add_parser("suite")
    p.add_argument("out")
    p.set_defaults(func=cmd_suite)
    p = sub.add_parser("fetch")
    p.add_argument("out")
    p.set_defaults(func=cmd_fetch)
    p = sub.add_parser("report")
    p.add_argument("run")
    p.add_argument("--suite", required=True)
    p.add_argument("--competition", required=True)
    p.add_argument("--table")
    p.set_defaults(func=cmd_report)
    p = sub.add_parser("selftest")
    p.set_defaults(func=cmd_selftest)
    p = sub.add_parser("classes")
    p.add_argument("--table", required=True, help="the 2024 table that `report --table` wrote")
    p.add_argument("--results2025", required=True, help="results.tsv of a run of the shipped solver on 2025")
    p.add_argument("--out")
    p.add_argument("--list", action="store_true")
    p.set_defaults(func=cmd_classes)
    a = ap.parse_args(argv)
    set_year(a.year)
    a.func(a)


if __name__ == "__main__":
    main()
