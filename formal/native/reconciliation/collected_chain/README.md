# Joining the reports of the collected chain

[qualify_collected.sh](../qualify_collected.sh) reproduces the qualification of
the collected chain and replays the retained timing studies. This package
reads the reports of the separate programs and ties them to one image, one
source and the same clocks. It proves nothing about the machine code itself.

* [joins.mkt](src/joins.mkt) checks that production, measurements, emulated
  steps, paths, accesses and Lean controls name the same regions. It counts
  every negative control and exposes the ten edits that `edited` makes.
  `regions` and `architecture` attach the SLEIGH and Sail comparison.
* [clocks.mkt](src/clocks.mkt) reads the raw trials again. `windows` computes
  the digest of each block of 120 pairs and compares the complete block with
  the report of the benchmark reader. `unique` finds a window that an earlier
  study already used. `consistent` is a second gate for the grouped studies.
  The driver compares it with the exit status of `blocked.py`.
* [decimals.mkt](src/decimals.mkt) rounds an exact decimal expansion to
  binary64. `shown` prints a report as Python's `json` module does.
* [rebuild.mkt](src/rebuild.mkt) pins the inputs of the two grouped links
  for `--objects`. `inputs` prints the digests of one link. They are those
  of `blocked.py`.
* `item` prints one member of a document.

```sh
sh formal/native/reconciliation/collected_chain/test.sh
sh formal/native/reconciliation/collected_chain/objects_test.sh
sh formal/native/reconciliation/qualify_collected.sh --controls
```

The test needs `MAKOTO_DRIVER` or a finished build, and jq. The controls also
build `grouped_reports` and `study_reports` with `KAMOTSU`. All clocks,
digests and reports in the fixtures are synthetic. The expected documents,
gate decisions and refusals came from the functions of the retired
`qualify_collected.py` and of `order_gate.py` and `blocked.py`. The measured links
are outside version control, so that run replaced the following parts:

* the pinned digests of the four studies and of the prefix file
* the timed program, which wrote generated trials
* the benchmark functions `boundaries`, `image`, `check_timing` and
  `frame_bytes`, which read the links and the printed timing table
* the Rust control and the kernel generator of `blocked.py`
* the image readers and `audit_layout`, which returned the synthetic reports

The joins, both clock readers and both gates ran unchanged. The fixtures
therefore test how reports are read and joined. They don't show that the
replaced parts accept the measured links.

`objects_test.sh` runs the mode `--objects` on synthetic links. A shell
script answers in place of Clang, and a copy of the driver, the plan and
this package gets the digests of the stand-ins. It needs Apple clang to
assemble the links. It doesn't show that a real compiler reproduces the
retained object.

## Replaying archives

```sh
d=formal/native/reconciliation
e=target/services-02
sh "$d/qualify_collected.sh" --consistency --evidence "$e" --output "$work/history"
sh "$d/qualify_collected.sh" --grouped --evidence "$e" --output "$work/grouped"
sh "$d/qualify_collected.sh" --replicas --evidence "$e" --output "$work/replicas"
sh "$d/qualify_collected.sh" --objects --evidence "$e"
sh "$d/qualify_collected.sh" --evidence "$e" --tools "$tools" --lean-bin "$LEAN_BIN" \
    --unicorn-sdk "$sdk" --engine "$work/engine" --sail "$sail" --output "$work/chain"
```

Exit status 2 means that valid measurements missed a gate. No mode runs a
timed program. `PYTHON` runs the benchmark readers `order_gate.py` and
`blocked.py`, which check the archives. The complete run also needs Z3 and
the engine of [pcode_effects](../pcode_effects/README.md). Set `ISA_TOOLS` to
the output of [isa_checks/tools.sh](../isa_checks/tools.sh) to reuse it.

`--objects` compiles the C object behind both links again with the `clang`
of `PATH` and compares it with its pin. The links also contain a retired
benchmark driver in Rust, so its sources are only checked against their
digests. Both retained builds of each link are read as data. Their digests
have to be the pinned ones and their sections have to agree.
