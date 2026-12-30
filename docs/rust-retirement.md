# Retiring Rust from Makoto

The goal is to build, test, verify and release Makoto from this checkout
without Rust source, generated Rust, Cargo or rustc. Work on one component
at a time. Follow the [repository rules](../AGENTS.md) and preserve each
independent reference before deleting the implementation that supplied it.

## Verified removals

| Removed Rust driver | Current implementation | Checks |
| --- | --- | --- |
| Settlement `control.rs` | [Payment width](../crates/makoto-cgen/benchmarks/settlement/control.mkt) | Checked and wrapping multiplication at both widths, ordinary and maximum inputs, invalid arguments |
| Norito `utf8.rs` | [Range differential](../examples/norito/conformance/utf8.mkt) | Independent scalar decoder, 62,967,555 comparisons per kernel selection and direct Makoto examples |
| `utf8_kernel.rs` | [Allocation cases](../crates/makoto-cgen/tests/utf8_kernel.mkt) | 95 suffix cases at 16 offsets and lengths 0 through 144, with identical ordered inputs and expected results to the prior probe |
| `crc16_kernel.rs` and `crc64_kernel.rs` | [Kernel tests](../crates/makoto-cgen/tests/kernel_tests.mkt) | Original independent bitwise C references, native and portable, optimized and sanitized |
| Codecs `reference.rs` | [Independent Makoto reference](../selfhost/maintainer/codecs.mkt) and [consumer](../libraries/conformance/codecs/src/main.mkt) | All six records match the original 6,026 bytes |
| Hashes `reference.rs` | [Makoto drivers](../selfhost/maintainer/hashes) and [independent vectors](../libraries/conformance/hashes/reference.txt) | All 88 records match the original 28,814 bytes |
| Benchmark `wide_division.rs` | [Makoto driver](../crates/makoto-cgen/benchmarks/wide_division.mkt) and [launcher](../crates/makoto-cgen/benchmarks/wide_division.py) | 28,672 operand pairs, both result sums, 378 timed samples, 5,652,480 signed and unsigned sanitizer cases |
| Windows `byte_order.rs` | [Makoto control](../formal/native/windows/byte_order.mkt) and [instruction shim](../formal/native/windows/byte_order.c) | 196,608 cases per architecture, high-bit clearing and refusal of the unbound identity function |
| Service JSON `reference.rs` | [Generic reference](../scripts/services-json/reference.mkt) and [client](../scripts/services-json/client.mkt) | 1,259 documents, 806 parser acceptances and 453 refusals, all 266 historical writer differences preserved |
| Service JSON `receipt.rs` | [Typed reference](../scripts/services-json/typed_reference.mkt) and [adapter](../scripts/services-json/receipt.mkt) | 18 identical payloads, 122 reader and 10 writer refusals |
| Norito `reference.rs` | [Frame and literal reference](../examples/norito/conformance/reference.mkt) and [client](../examples/norito/conformance/driver.mkt) | All 142 archived cases, byte agreement both ways on 102 frames and ten literals, 18 binary and 13 literal rejections |

Both standalone conformance workspaces, the service manifest template
and their lockfiles were removed.
The [bootstrap job](../.github/workflows/kamotsu-package-tests.yml) runs the
payment and UTF-8 checks, all 12 kernel builds, the wide division benchmark
and the byte order control. It also runs both service references' unit tests,
the response checks, the full generic corpus and the Norito frame and literal
comparison. The Windows job uses the checked-in cases,
build options and byte order snapshot. The POSIX job regenerates and
compares them. The library suites require local source packages.

## Repeat the checks

Start at the repository root with a [bootstrapped seed](../selfhost/README.md#start-without-rust),
Clang and Python 3.12. The [codec](../libraries/conformance/codecs/README.md)
and [hash](../libraries/conformance/hashes/README.md) instructions list the
library sources needed for the last two commands.

```sh
py=$(command -v python3.12)
export PATH=/usr/bin:/bin
python3 -B crates/makoto-cgen/benchmarks/settlement/run.py
python3 -B examples/norito/conformance/utf8.py
python3 -B examples/norito/conformance/utf8.py --portable
"$py" -IB examples/norito/conformance/compare.py
sh selfhost/maintainer/kernel-test.sh
sh formal/native/windows/byte_order.sh
bench=crates/makoto-cgen/benchmarks/wide_division.py
python3 -B "$bench" --check
work=$(mktemp -d)
python3 -B "$bench" > "$work/division.json"
python3 -B "$bench" --report "$work/division.json" --seed target/selfhost/makoto-seed
mkdir "$work/services"
sh scripts/services-json/build.sh "$PWD/target/selfhost/makoto-seed" "$work/services" tests
"$py" -IB scripts/services-json/test_reference.py
"$py" -IB scripts/services-json/test_receipt.py
"$py" -IB scripts/check-services-json.py
"$py" -IB scripts/check-services-json-receipt.py --niue-payments ../niue-payments
python3 -B libraries/conformance/codecs/compare.py
python3 -B libraries/conformance/hashes/compare.py
```

The first pass used macOS ARM64, a compiler built from the checked C11 seed
snapshot and a separate directory containing only the inputs for these tests.
Negative controls rejected a changed validator, a shortened build list,
incorrect CRC values and changed reference data. The exhaustive UTF-8 runs
exercise the C kernels directly. A smaller set exercised the Makoto validator
with contracts. Windows execution, the full `--source` differential, legacy
compiler dispatch, signed releases and proof qualification remain separate.

The next two replacements ran together without Git history, Rust files or
Rust tools. The division driver uses the seed's `u128` operators as the
third kernel. Both historical C fixtures retain their original digests.
A synthetic historical report rendered byte for byte as before. Changed
answers, sums, fixture bytes, ABI layout, compiler identity and 14 malformed
reports were rejected. The byte order test ran on macOS ARM64 and x86-64
under Rosetta. Both Windows COFF objects contained the intended instruction.
Native Windows execution remains with CI.

The linked ARM64 helper text matched the two pinned hashes. Lean 4.30.0
and leanchecker replayed the arithmetic, word equations and lifted traces
from those instruction bytes. All 16 mutation controls were rejected.
The [ARM audit](../formal/native/wide_division_arm/check.sh) now lifts the
paths in Makoto and uses the [Mach-O reader](../formal/native/image/src/main.mkt).
Both tools need a Kamotsu built from this checkout. The seed rejected the
reader's `Image` record and the installed Kamotsu 0.1 could not build its
0.2 manifest. The separate Rust observer used by the compiler audit remains.

The [service comparisons](services-niue-receipts.md) ran on macOS ARM64 in a
standalone directory with the verified seed, Python 3.12 and a pinned receipt
fixture. Both reports matched the checkout runs byte for byte. The models
use the standard library independently of the client. Their full outputs
matched independent expectations in optimized and ASan/UBSan builds.
The generic report retained the historical difference digest
`dd8db3ff0b93f4edc61bc6deae8437a3e83ca7b01a5f25f2a9cb170115eaca37`.
`--require-parity` still failed on 146 documents. The typed test also accepts
`--fixture FILE` instead of a local Git repository. These checks did not rerun
the optional checked package or the earlier proof qualification.

The [Norito comparison](../examples/norito/README.md#frame-and-literal-conformance)
ran with the pinned packages in a standalone tree, then with the local
`libraries/norito` checkout. The original Iroha `89227f74` harness supplied
the inputs. Labels absent from it came from the old reference. The regenerated
program for the historical backends matched all 128,739 archived bytes,
SHA-256 `fb24a8e6a1c367116de4d9cb3deef0c74be0c2ccf691f0bb3ab8e644b8c968a9`.
The launcher also checks the 23,138-byte vector stream and 20,408-byte
expected reply. The seed and sanitizer runs matched. Changed vectors,
program text, payloads, missing or additional lines and false declarations
of success failed the checks. The reader accepted all 18 repaired frames and
refused 6,332 truncated inputs. The earlier 2,920-obligation release and
public ABI measurements remain separate.

## Remaining inventory

Twelve removals reduced the working tree from 1,236 to 1,224 Rust source
files. There are also 57 Rust templates and fragments, including the two
`.rs.txt` files used by the stream emitter. Counts include non-ignored
untracked files and exclude deleted paths and ignored build artifacts.

| Directory | `.rs` | `.rs.in`, `.rs.inc`, `.rs.txt` | Callers to migrate |
| --- | ---: | ---: | --- |
| `crates/` | 1,092 | 10 | Compiler, package commands, proof tools, tests, benchmarks and emitters |
| `formal/` | 74 | 47 | Lean observers, search tools and platform qualification |
| `libraries/` | 38 | 0 | Host caller and configuration studies |
| `examples/` | 20 | 0 | Norito and learning benchmarks and conformance tests |

There are 15 files named `Cargo.toml` and two named `Cargo.lock`. Also account
for templated manifests, renamed lockfiles, inline snippets, generated
sources, patch fixtures and commands in workflows and documentation.
Recount from the working tree after each port.

```sh
git ls-files --cached --others --exclude-standard -- \
  '*.rs' '*.rs.in' '*.rs.inc' '*.rs.txt' \
  'Cargo.toml' 'Cargo.lock' '*/Cargo.toml' '*/Cargo.lock' |
while IFS= read -r file
do
  if test -f "$file"
  then
    printf '%s\n' "$file"
  fi
done | awk -F/ '
  $NF ~ /^Cargo\./ { cargo[$NF]++; next }
  /\.rs$/ { sources[$1]++; next }
  { fragments[$1]++ }
  END {
    for (d in sources) print d, sources[d], fragments[d]+0
    for (f in cargo) print f, cargo[f]
  }'
```

## Next ports and completion criteria

1. Port the [strict scalar CRC64 benchmark](../examples/norito/benchmark/strict_scalar.py),
   including its generated Rust wrapper. Retain the independent reference,
   8,272 input comparisons, arm64 instruction checks and paired CPU and wall
   times. The shared timing module also serves other benchmarks. The
   [conformance launcher](../examples/norito/conformance/compare.py) still
   exports a legacy build helper to `compare.py`, `literal.py`, `parallel.py`,
   `strict_scalar.py` and `typed.py` in the benchmark directory. Remove it
   when its last importer moves.
2. Retire standalone example drivers, service comparisons and host studies.
   Keep independent oracles for results, errors and wire formats. Replace
   each caller and remove its build inputs with the corresponding port.
3. Move remaining compiler and package callers to the [compiler](../selfhost/src/compiler.mkt)
   and [package driver](../selfhost/tools/package.mkt). Check diagnostics,
   artifacts, platform behavior and locked rebuilds before removing crates.
4. Qualify proof generation, independent verification and the formal observers
   against the [native proof tasks](native-proof-tasks.md). Preserve signed
   Ofuda replay, rejection cases and the independent soundness audits.
5. Remove the remaining Rust build and generation paths. Verify a clean
   snapshot bootstrap, standalone kit, complete test suite and supported
   release and verification workflows without either Rust tool on the path.
