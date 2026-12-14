# Host trial diagnostics

[Export the trial packages](../README.md#reproduce-the-trials) and produce
their coverage reports first. From the workspace root, run

```sh
python3 -B libraries/studies/host-callers/diagnostics/check.py \
    "$work/iroha_config" "$work/iroha" "$work/iroha_p2p"
```

The [runner](check.py) builds the Rust libraries together from this
checkout in a new Cargo target directory using the locked offline graph.
Use a fixed source revision for the compiler and the diagnostic. The
optional `--driver FILE` takes an already built copy of [trial.rs](trial.rs).
Pass `--require-complete` to fail when a report has open proof obligations
or the package specification check has outstanding requirements.

## Reading the results

For each export the runner checks the linked inventory on disk. The
Rust driver loads the original package and regenerates every Ukehi goal.
It compares the package tree and the ordered IDs, classes and goal digests
to the report. It uses the recorded replay outcomes for this diagnostic.
Run `proof-coverage` to reproduce those outcomes. The driver cannot certify
a release.

The driver asks the compiler for each public function's example records
and evaluates the package's specification rules over the complete linked
program. O0913 concerns a positive example. O0914 concerns a negative
example for a function without a singleton exemption. The output
distinguishes two situations.

* **missing** means that even crediting every generated obligation would
  leave the requirement unmet.
* **open** means that proving the existing obligations could meet it.

The second evaluation only classifies the diagnostic. It changes no
evidence or policy. A release also has to meet each dependency's own
policy and the verifier's requirements. The example counts overlap across
the three exports.

## Configuration regression checks

With the same exported configuration tree and its coverage report, run

```sh
study=libraries/studies/host-callers/diagnostics
python3 -B "$study/check.py" --config-regressions "$work/iroha_config"
python3 -B "$study/controls.py" --kamotsu target/release/kamotsu "$work/iroha_config"
```

The [baseline](configuration.json) pins the ordered IDs and classes as
the SHA-256 of UTF-8 rows `id<TAB>class<LF>`. The diagnostic checks the
actual goal digests against the current program. A new open ID or example
gap fails the comparison even if another one closed. A changed inventory
or case count needs review. Closing a recorded gap is allowed.
`--require-complete` remains the gate for zero gaps.

The [controls](controls.py) change one reader guard, policy boundary,
default or quantity decision at a time in a temporary copy. Each altered
item must retain its original IDs and reopen exactly one postcondition
with K0201. The full trial retains the original source.

To run just the reader boundary checks, use `check.py --check-paths`
with the exported configuration directory. No coverage report is needed.
The diagnostic sets the interpreter's scratch budget to zero to observe
the first allocation before any filesystem access. For each reader it
tests seven buffer sizes and eight requested prefix lengths, including
4095, 4096 and the largest 64-bit word. Each rejected 38 malformed
lengths and reached allocation on 18 valid lengths. A valid prefix may
be shorter than its buffer.

Without the early checks even an empty path exhausted the 2 MiB default
workspace. Valid-length calls still need an 8 MiB arena and a 256 KiB
path buffer. The zero-budget run stops at allocation and does not test
file contents.

## Configuration execution

For `iroha_config` the interpreter additionally checks constants, tests
and examples in the original linked program. The driver refuses an open
item outside the executed test list. Every test and example must run
successfully within the default limits. Failed, unknown or ill-defined
checks, unexplored ghost branches and dropped records all fail the run.

The Apple ARM64 trial ran 98 tests and 330 examples in 9,571,156 steps.
The interpreter recorded 1,115,055 held checks. The 34 test bodies
containing the 83 open assertions accounted for 957,658 of these checks.
These counts include dynamic checks of contracts, invariants and other
obligations throughout the callees. A passing test can take just one
branch of an assertion's proof context. The native proof obligations
remain open.
