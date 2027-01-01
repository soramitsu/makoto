# NativeProof audit runner

Run these commands from `formal/lean` with `kamotsu` on the path. `MAKOTO_SEED`
names the compiler that builds the production observers.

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

The [slice and renderer checks](src/sources.mkt) read the production modules
[`np_windows.mkt`](../../../../../toolchain/nativeproof/np_windows.mkt) and
[`ob_render.mkt`](../../../../../toolchain/obligations/ob_render.mkt). The
reader translates the template and the operands of the new slice claim and
compares the result with the tracked Lean definition. The rest of the module
has a reviewed digest. The renderer check derives four choices from the let
rendering before running the checked examples.
[`reviewed.tsv`](reviewed.tsv) lists the constructors behind both checks with
their digests. After a reviewed change the runner prints the new digest of
the first item that differs. Each row of `vector_slice.tsv` and
`field_slice.tsv` names a single control edit. The interning check runs the production lowerer
[`np_lower.mkt`](../../../../../toolchain/nativeproof/np_lower.mkt) against
the independent linear scan in
[`probes.mkt.in`](../production/lower/probes.mkt.in).

The worklist checks observe the branch expansion
[`np_expand.mkt`](../../../../../toolchain/nativeproof/np_expand.mkt). The
[launcher](worklist.sh) appends [cases](../production/gates.mkt.in) to a copy
of the module, visits a gate in all 810 local states and splits a case on
each kind of gate and each value of its first operand. A known operand never
splits, which the table records as 0. Three copies with a changed function or
split supply the counterexamples. The queue table records the order of the
assigned ports for the scheduler model. The [reader](src/worklist.mkt)
compares the text of the functions with reviewed digests, lifts six choices
of the loop and reads its three limits.

The [prefix check](prefix.sh) lifts seven choices of the same module and runs
it with [cases](../production/expansion.mkt.in) that end for each reason. The
copy records the reason, and a matrix is printed only after the expected one.
Five changed copies supply the controls.

The separate big integer corpus accepts a path to the compiler under test.

```sh
bash audit/NativeProof/big_integer_corpus.sh ../../target/makoto/bin/kamotsu
```

Its case file contains one specification, body and zero or more edits per
module. The Makoto generator expands the named integers with `std::bigint`
and applies each edit to a fresh copy. Coverage runs with the evidence cache
disabled. Every generated module must occur in the reports, and every false
variant must leave an obligation open.

The [inventory reader](../lowering/src/items.mkt) resolves complete
declarations of the toolchain by file and name. The ordered text and its file
labels are part of each [reviewed source digest](../lowering).
The two countdown projections read `read_spec` and `walk` of
[`ob_schemas.mkt`](../../../../../toolchain/obligations/ob_schemas.mkt) and the
helpers that both call. The [compiled probes](../production/countdown_rules.mkt.in) give
`read_spec` Core expressions of every kind and put a good and a bad recursive
call into every place of a term that `walk` can reach. The conditions and the
occurrences are [observed](countdown.sh) in a program built with a changed copy
of the module. The copy records each condition after its walk and each
recursive call before its check, and it has the
[functions](../production/countdown_walk.mkt.in) that write the record as Lean
values. The occurrence check reads the Core of three small packages: a function
with two calls, one with a division, and one whose argument does not decrease.
The walk has to refuse the last one. `COUNTDOWN_OBSERVER` names a prebuilt
observer.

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

The [Core inventory](../lowering/src/schema.mkt) reads every declaration of the
Core schema, not only the items that the ledger selects. It checks each place
that can hold a statement list and refuses added places. The ledger observer
links its 23 changed
implementations against the same Cargo artifacts as the original.
An [observer](../production/declarations.mkt) of the obligation generator
writes the declarations of two small programs after it has compared their
fields, variants and default values with its own. It also requires that four
other programs are refused. `DECLARATIONS` names a prebuilt observer.
The [default declaration checks](src/declarations.mkt) first check the four
emitted Lean modules. Each of eight changes must elaborate before its
consumer rejects it. Historical generated comments are retained so existing
Lean files compare byte for byte. The [loop inventory](../lowering/loop_cut.json)
uses the same reader for declarations, scoped methods and entire modules.
The [loop initialization check](../LOOP-INITIALIZATION.md) also verifies
the originally sealed recording.
