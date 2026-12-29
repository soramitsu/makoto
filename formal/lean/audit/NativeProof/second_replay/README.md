# The second command after an insertion refusal

With a Kamotsu built from this checkout and an
[exported table history](../payload_trace/README.md), run from `formal/lean`.

```sh
bash audit/NativeProof/local_c_second_live.sh --history history --controls
```

The driver stages the two C sources in a temporary directory. For archived
sources add `--sources DIR`, where `DIR/plain/process.c` must match the
history. In either mode it compiles plain and observed C with and without
ASan/UBSan and runs each pair in a new process.

Each of the [five initial refusals](../first_refusal/cases.json) precedes
all [fifteen second commands](cases.json). A second command contains the
allocation refusal index, the key bytes and, for insertion, the value
bytes. Omitting the value requests removal. These are the cases in
[the Lean check](../LocalCDirectSecondCases.lean.inc).

The Makoto program predicts the reply, owner IDs, fresh grants and drops,
bucket contents, live descriptor images and destruction order. It checks
every measured address for alignment, range and overlap during its lifetime.
Only the slab allocator requires first-fit reuse. For observed builds the
program also checks stack locations and generates the hash, search, transfer
and guard events. The [submission planner](../submission_plan/README.md)
expands those predictions to primitive calls. The five projections, complete
call order and [descriptor readbacks](../submission_trace/README.md) must
all agree.

Each 75-pair run has 40 insertions, 20 repeated refusals, 15 removal misses,
110 second-call grants, 80 descriptor checks and 80 final releases. Each
observed run checks 5,060 transfer records. System allocation has 36,530
stdio calls. The slab preamble adds 75 calls. With `--controls`, the
[independent mutation generator](../second_controls/README.md) changes
184 captures per observed run. Each edit must be distinct and rejected
for the specified reason.
