# Configuration reader proof study

Both [TOML](../../patches/toml-5729b2e5-services.patch) and
[the configuration reader](../../patches/iroha_config_base-685d4811-services.patch)
are pinned Makoto 0.2 [services exports](../../README.md#exporting-a-services-library).
All **6,674 obligations** replay under `makoto-linear/4`. The standalone TOML
export replays 5,405 of these, including the same linked libraries.
The 0.1 exports are unchanged.

## Reproduce the inventory

The five local repositories in [revisions.json](revisions.json) must contain
the pinned Git objects. The exporter reads those objects and patches fresh
copies, leaving any local changes in the library checkouts alone. It needs
Python 3.11 or later, which `PYTHON` can name. [proofs.sh](../proofs.sh)
builds the Makoto program that reads the prover's answers, with the
[self-hosted tools](../../../toolchain/README.md#start-without-rust) in
`BIN`. From the workspace root, build the package driver once and run

```sh
sh toolchain/driver/build.sh target/toolchain/makoto-seed target/makoto
sh libraries/studies/proofs.sh target/proofs
sh libraries/studies/configuration/check.sh prove target/makoto/bin/kamotsu target/proofs
```

Add a new directory as the last argument to keep the sources and
`coverage.json`. The [checker](check.sh) compares the digest of each exported
package, hides Lean and elan, disables the evidence cache, checks definition
admission and compares the ordered IDs, classes and goal hashes with the
[reference inventory](expected.json). A reopened obligation fails the
comparison even if more goals now replay overall. `check.sh compare
target/proofs REPORT` compares an existing coverage report. To exercise the
comparison logic, run [check-test.sh](check-test.sh) for the inventory and
[proofs-test.sh](../proofs-test.sh) for the edits, answers and reports.

```sh
sh libraries/studies/configuration/check-test.sh target/proofs
sh libraries/studies/proofs-test.sh target/proofs
```

The command then proves six original items and changes one expression
at a time in a separate temporary copy. The [fourteen controls](controls.tsv)
require the same ordered list of obligations and the exact expected
open IDs with diagnostic K0201. A parse error, crash or unrelated proof
failure cannot satisfy a control. The command also proves the
[four deep key assertions](deep_keys.mkt) in the same disposable copy.
Reversing the duplicate claim must reopen just the second assertion.

## Reproduce the release checks

On Apple ARM64, run each export in the interpreter, checked native code,
AddressSanitizer and ThreadSanitizer. The commands also compare coverage
to the released Ofuda, verify independently and rebuild from an empty
target under the lock.

```sh
sh scripts/check-services-libraries.sh --package toml --sanitize
sh scripts/check-services-libraries.sh --package iroha_config_base --sanitize
```

Use `--native` for the interpreter and ordinary native run. TOML is pure.
Only the configuration reader needs `fs`. Its conformance executable has
a separate manifest. These local releases use `--unreviewed` and confer
no specification approval.

## Check the interpreter budget

The ordinary test command allows a specification check to return
`unknown`. The [diagnostic run](diagnostics.sh) checks every test and
example with the default limits. It rejects unknown results, failed or
ill-defined checks and unexplored ghost branches. It also pins the case
and check counts for each export. This measures the interpreter on the
current corpus. The proof and release checks above remain separate.

The script has the Makoto front end check each exported library and runs
the resulting Core program in the [Makoto interpreter](../cases.mkt). It
needs a [bootstrapped toolchain](../../../toolchain/README.md#start-without-rust)
and Python 3.11 or newer for the export. Set `PYTHON` when the default
`python3` is older and `BIN` when the toolchain is not in `target/toolchain`.
`TOOLS` can name a directory that [core.sh](../core.sh) has already filled.

```sh
bash libraries/studies/configuration/diagnostics.sh
```

## Run the tests with contracts checked

Compiled programs run the same tests and examples with every contract
checked, 227 for the TOML reader and 248 for the configuration library.
A third program calls the two functions whose examples pass fixed arrays.
They need the [self-hosted tools](../host-callers/diagnostics/README.md#comparison-programs)
and a C11 compiler, but no Rust. A compiled run has no step limit, so the
interpreter check above still measures the budget.

```sh
work=$(mktemp -d)
python3 -B libraries/checkout.py --export-services iroha_config_base "$work/sources"
for name in toml_examples config_examples config_array_examples
do
    sh libraries/studies/host-callers/diagnostics/compare.sh "$name" "$work/sources"
done
```

## Compare the native reader with recorded answers

The [comparison](vectors.sh) exports the libraries and builds the [record
program](vectors.mkt) with a [bootstrapped toolchain](../../../toolchain/README.md#start-without-rust).
Another [program](vector_cases.mkt) writes the queries and compares the
answers. `BIN` names the toolchain when it is not in `target/toolchain`, and
`PYTHON` the interpreter for the exporter. Use `--sources DIR` for an
existing export, which needs no Python, `--kamotsu FILE` to build with that
executable instead and `--answers FILE` to keep the answers of the reader.

The [program script](../program.sh) removes the [specification text from
the code](../erase.awk) first, because the contracts are too slow for the
longest documents. A native build erases it too. The diagnostic run above
checks the contracts of this library in its tests and examples.

```sh
sh libraries/studies/configuration/vectors.sh
```

The script fixes the SHA-256 of the 2,016 queries, of the recorded answers
and of the corpus in the exported library. [The table](vector_documents.tsv)
holds the 101 documents of that corpus, and the program makes the other
queries. With an export, `vectors-test.sh` changes the queries, the answers,
the scripts and the library and requires a refusal each time.

```sh
sh libraries/studies/configuration/vectors-test.sh EXPORT
```

The original reference was the Rust crate `toml` 1.1.8+spec-1.1.0 with
`toml_parser` 1.1.7, called through `str::parse::<toml::Table>`. Only Cargo
can build that program and this repository no longer runs Cargo. The
[recorded answers](vectors.txt) therefore come from another program,
`tomllib` in Python 3.15.3. It reads TOML 1.1 and shares no code with the
reader. Three recorded answers follow the syntax verdicts of the corpus, which
the crate met, instead of `tomllib`.

* `tomllib` accepts integers of any size. The two integers just beyond the
  signed 64-bit range are recorded as refused.
* `tomllib` refuses `a.b.c=3` in `[x]` after `[[x.a]]`. It is recorded as
  accepted with the value 3.

The 2,016 distinct queries include 1,403 comparisons with the recorded
answers and 157 checks of the reader's own limits and exclusions. They
exercise escaped and UTF-8 keys, equivalent spellings, row boundaries,
duplicate fields, exhausted name storage and 192 inline cases with
three to 31 key components. The query protocol limits paths to 255
bytes. Longer decoded names are tested by querying an absent field
and checking whether the reader accepts the document.

The other 456 queries vary the decoded width and component count of
inline keys independently. Escaped spellings can be longer than the
decoded UTF-8 path. The Makoto limit is 512 decoded bytes including
separators. The crate stops at 80 components (`LIMIT` in its
`src/de/parser/mod.rs`) and `tomllib` has no limit. The runner keeps the
answers of both references for every case.

| Reference | Both accept | Both refuse | Only Makoto accepts | Only the reference accepts |
| --- | ---: | ---: | ---: | ---: |
| Rust `toml` 1.1.8 | 48 | 298 | 74 | 36 |
| Python 3.15.3 `tomllib` | 122 | 228 | 0 | 106 |

The crate's row was measured when the study still built it. The runner now
derives it from the limit and requires the same four counts from the
reader's output. That earlier run also matched the crate on the 1,403
queries. The crate's output was not kept.

## What the contracts establish

| Module | Replayed | Total |
| --- | ---: | ---: |
| TOML reader | 2,595 | 2,595 |
| Address | 852 | 852 |
| File and path handling | 283 | 283 |
| Tagged literals | 134 | 134 |
| Norito, SHA-2 and SIMD UTF-8 | 2,810 | 2,810 |
| **Package** | **6,674** | **6,674** |

The address proof covers conversion between bytes and 16-bit words, the
first longest run of at least two zero words, hexadecimal widths and
rendered lengths. The TOML key proof relates all 512 bytes of the path
buffer to the decoded components, including the untouched suffix. A
cursor test checks absolute spans on an offset slice, a quoted assignment,
successive fields, end of input and an error after a valid field.

Namespace binding traverses dotted paths, checks ownership and collisions,
promotes implied tables and starts a fresh namespace for each row of an
array of tables. Tests include a conflict with an existing dotted leaf,
distinct inline siblings and an equivalent quoted spelling of a duplicate.
The [milestone history](../../../docs/native-proof-tasks.md#configuration-reader)
tracks all 27 original open assertions by family.

The value scanner now follows every component of an inline key, including
the parent namespace at each step. A separate countdown covers the binding
steps between value transitions. The proof connects each completed
binding to the next scanner state. The earlier two-component restriction
on the proposed namespace is gone. The reader still implements the
bounded configuration grammar described in its exported README.
