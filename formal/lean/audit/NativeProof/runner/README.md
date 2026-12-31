# NativeProof audit runner

Run these commands from `formal/lean` with `kamotsu` and `rustc` on the path.

```sh
bash audit/NativeProof/runner/test.sh
lake build --wfail Makoto.V2 Makoto.Proof.Seq Makoto.Proof.Termination Makoto.Proof.Word
MAKOTO_AUDIT_JOBS=4 lake env bash audit/NativeProof/check_modules.sh
```

The first command checks argument boundaries, failure reporting, missing and
cyclic imports, a failed standalone replay, source generators, the slice
and renderer comparisons, the interning probe and inventory validation.
It uses small stand-ins for Lean to make failed imports
reproducible. The last command compiles and independently replays the actual
modules. The default worker count is one.

The Makoto process owns the job list and dependency graph. It sends the
host a counted sequence of NUL-terminated arguments for each independent
command. The host returns a job number and exit status. A local Lean import
becomes available only after both Lean and leanchecker accept it.

The enclosing `check.sh` builds this package and the shared `lowering`
extractor once each in a temporary directory.
Its independent checks still invoke their own compilers, observers and proof
readers. The Unicode check runs an [observer](../production/canonical_strings.mkt)
of the production writer. Its [changed writers](../production/strings.tsv)
are built from copies of the two production modules. `CANONICAL_STRINGS`
names a prebuilt observer, otherwise `MAKOTO_SEED` names the compiler.
Use `--write` on a source generator only when explicitly regenerating a
reviewed Lean module.

The [slice and renderer checks](src/sources.mkt) compare the production
items against reviewed Rust tokens in `*.txt`. The two slice templates
leave a `CONDITION` marker for the actual Rust expression. The reader parses
that expression and compares its Lean translation with the tracked definition.
The renderer check derives four decisions from the actual let arm before
running the checked examples. Each row of a `.tsv` file names a single
control edit. The interning check runs the production lowerer
[`np_lower.mkt`](../../../../../toolchain/nativeproof/np_lower.mkt) against
the independent linear scan in
[`probes.mkt.in`](../production/lower/probes.mkt.in).

The worklist checks use a restricted set of Rust operations for assignment
and propagation. The [launcher](worklist.sh) compiles the extracted methods
in the original three-port harness, runs all 810 local states and six forks,
and repeats the observation for three altered methods or forks. The queue
probe records the order of appends for the scheduler model. The scheduler
also checks the digest of the normalized loop and reads its three limits
from the production source.

The separate big integer corpus accepts a path to the compiler under test.

```sh
bash audit/NativeProof/big_integer_corpus.sh ../../target/release/kamotsu
```

Its case file contains one specification, body and zero or more edits per
module. The Makoto generator expands the named integers with `std::bigint`
and applies each edit to a fresh copy. Coverage runs with the evidence cache
disabled. Every generated module must occur in the reports, and every false
variant must leave an obligation open.

The [inventory reader](src/listing.mkt) resolves complete declarations by
file and name, including methods scoped to their impl. The ordered text and
its file labels are part of each [reviewed source digest](../lowering).
The two countdown projections and the recursive schema audit share the nine
dispatch edits in [linked.json](linked.json). The [compiled probes](src/countdown.mkt)
include the current traversal budget and its visit method. The occurrence
probe adds two recording calls and reads the actual emitted definition through
a temporary crate accessor.

Run these from `formal/lean` after building the audit modules.

```sh
bash audit/NativeProof/lowering.sh countdown_projection --mutations --compiled
bash audit/NativeProof/lowering.sh countdown_emitted --mutations --compiled
bash audit/NativeProof/lowering.sh countdown_guard_keys
bash audit/NativeProof/lowering.sh countdown_occurrences
bash audit/NativeProof/lowering.sh source_assumptions --mutations
bash audit/NativeProof/lowering.sh carrier_defaults --mutations --declarations
bash audit/NativeProof/lowering.sh assumption_ledger --mutations --compiled
bash audit/NativeProof/loop_cut.sh --mutations
```

The [Core inventory](src/carriers.mkt) also scans files that are absent from
the ledger's selected items. It checks all 14 known statement carriers and
refuses added declarations. The ledger observer links its 23 changed
implementations against the same Cargo artifacts as the original.
The [default declaration checks](src/declarations.mkt) first check the four
emitted Lean modules. Each of eight changes must elaborate before its
consumer rejects it. Historical generated comments are retained so existing
Lean files compare byte for byte. The [loop inventory](../lowering/loop_cut.json)
uses the same reader for declarations, scoped methods and entire modules.
The [loop initialization check](../LOOP-INITIALIZATION.md) also verifies
the originally sealed recording.
