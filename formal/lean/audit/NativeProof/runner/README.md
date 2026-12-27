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
readers. For the Unicode check, `paths.txt` describes the expected Rust
writer paths. Only the extracted production writer and `writer.rs` are
compiled into the scalar probe. Use `--write` on a source generator only
when explicitly regenerating a reviewed Lean module.

The [slice and renderer checks](src/sources.mkt) compare the production
items against reviewed Rust tokens in `*.txt`. The two slice templates
leave a `CONDITION` marker for the actual Rust expression. The reader parses
that expression and compares its Lean translation with the tracked definition.
The renderer check derives four decisions from the actual let arm before
running the checked examples. Each row of a `.tsv` file names a single
control edit. The [interning probe](src/intern.mkt) extracts the production
method and storage layout for the independent Rust linear-scan oracle.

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
