# Retained proof series

The [archive host](../lifetime_archive.sh) reads one retained qualification and every proof below it. It calls this package for the decisions that no other reader makes: the evidence pins, the coverage request, the observations of each stage, the final report and the edited files of the negative controls.

* `identity`, `inventory`, `request` and `summary` take a stage, the [pins](../proof_series/archives.json) and the regenerated inputs. A fingerprint, a file list or a total that differs from its pin is a refusal.
* `observation` checks the counts of one stage against the regenerated machine and the earlier observation.
* `measured`, `helper`, `inputs`, `relocations` and `files` connect two inputs of neighboring stages.
* `repeated` checks the record that a [local driver run](../measured_sources.sh) wrote after it had reproduced a retained report. The record names that report and the pinned kernel object by digest.
* `pretty`, `line`, `select`, `size`, `sum`, `text`, `names`, `labels`, `overlay`, `flip` and `shorten` read or change one document for the shell host.

The host regenerates each source and machine record, replays the probes with their own readers and compares the complete reports. It never runs a program or a recipe from the archive. The projection study keeps its reader next to the benchmark, so stage `projection` and later also need `python3.12` for [`projection.py`](../../../../crates/makoto-cgen/benchmarks/reconciliation/projection.py).

Run the test from the root with a Makoto compiler from this checkout. It needs no archive and no Lean.

```sh
KAMOTSU=kamotsu sh formal/native/reconciliation/archive_replay/test.sh
```

`cases.tsv` in the fixture lists the recorded requests: the exit status, the expected document and the arguments. `@N` names a document. The requests come from runs in which the retired Python host and this one gave the same report or the same refusal on stand-in archives. The archives of the recorded qualifications are not in this repository, so the test does not replay a real proof. The test also [silences](../batch_paths/silent.sh) the calls of the host one at a time, for the controls of `bridge` and for single steps of the replay. A call without an answer must stop the host.
