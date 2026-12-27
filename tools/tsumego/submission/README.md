# Go capture benchmark submission

The release pairs the [20 selected CNFs](../competition.tsv) with a one-page
description of the benchmark family. The ZIP contains `go-tsumego.pdf` and
20 plain DIMACS files under `instances/`. The paper illustrates how a single
Black opening can lead to different winning moves after two White replies.

## Files for registration

From the repository root, the two deliverables are
`output/go-tsumego-submission.zip` and `output/pdf/go-tsumego.pdf`.
The PDF is also inside the ZIP. The archive is about 18.32 GB and needs
a ZIP64 reader. The CNFs take 74.67 GB after extraction. Keep the
[answer manifest](../competition.tsv), [timings](../competition-times.tsv),
[proofs and run notes](../unsat.md) separate from the upload.

For the [2026 Main Track](https://satcompetition.github.io/2026/benchmarks.html),
at least ten of the 20 new benchmarks should take MiniSat over a minute
and the team's solver at most an hour. Seventeen met both criteria locally.
The [registration instructions](https://satcompetition.github.io/2026/rules.html)
allow a link to the benchmarks. Recheck the rules for the intended edition,
the author line and the timing criterion on the solver build being entered.
The solver has its own system description.

## Check the release

Use Python 3.11 or later. The first command checks both files against the
saved release digests. The second reads the ZIP without extracting it.
It checks every CNF against the recorded SHA-256 digest, requires the same
PDF inside and outside the ZIP and rejects missing, repeated or extra files.

```sh
(cd output && sha256sum -c go-tsumego.sha256)
python3 tools/tsumego/submission/verify.py
```

## Rebuild

1. The [paper source](paper.py) includes the text and draws the three
   positions from the [5×5 example](../boards/toy5.txt). Table I uses the
   board files and manifest. On Ubuntu, the fonts are Liberation Serif
   (`fonts-liberation`) and DejaVu Serif (`fonts-dejavu-core`).
   Build the PDF and inspect it at full size.

   ```sh
   uv run --no-project --with reportlab==5.2.0 python tools/tsumego/submission/paper.py
   ```

2. Generate the CNFs in a fresh directory. An existing set can be used
   with `--check-only`. The example uses one CPU. Choose a free CPU on
   the host in place of 23.

   ```sh
   mkdir -p log/go-release/instances output
   (ulimit -v 31250000
    taskset -c 23 python3 tools/tsumego/suite.py log/go-release/instances --competition)
   ```

3. Build a fresh ZIP, check the members and record new digests. The ZIP
   command below uses Info-ZIP with ZIP64 support. Compression and file
   timestamps can change the archive digest. The CNF digests must match.

   ```sh
   set -e
   cp output/pdf/go-tsumego.pdf log/go-release/
   (cd log/go-release
    test ! -e submission.zip
    LC_ALL=C zip -q -1 -X submission.zip instances/*.cnf go-tsumego.pdf)
   python3 tools/tsumego/submission/verify.py log/go-release/submission.zip
   mv log/go-release/submission.zip output/go-tsumego-submission.zip
   (cd output && sha256sum go-tsumego-submission.zip pdf/go-tsumego.pdf > go-tsumego.sha256)
   ```
