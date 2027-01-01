# Private record import experiment

[build.sh](build.sh) checks the compiler input against the existing
[qualification](../../seed.qualification), applies [one patch](compiler.patch)
to a fresh copy of [symbols.mkt](../../src/symbols.mkt), then checks the
resulting input digest. Only the development compiler uses this change.
The installed tools, proof profile and seed retain their original inputs.

## Lookup

The function and marker offsets from `build_catalog` and the type pairs
from `index_records` both follow source order. At each possible `use`,
advance through offsets strictly before that row, just as `indexed_section`
does. Only a marker can change the owner. Check each new marker with
`import_owner`, including implementation, specification and proof frames
with equal names and the root's `main` companion. The unmarked root
starts with the end-of-input owner.

The cursor only rules out candidates. Stop filtering when it reaches the
size of the type table, so that a long function list cannot dominate a
sparse import search. A candidate still needs the exact keyword, module,
member and enclosing section. Records still resolve in declaration order.
A first-byte mismatch avoids token comparison for unrelated names.
`record_code` has already checked the member offset. The optional table,
lexical fallback, visibility rules and type identities are unchanged.

## Reproduce from the repository root

On macOS with the system C11 compiler and `patch`, use a seed built from
the pinned snapshot with the same flags as the experiment.

```sh
set -eu
export PATH=/usr/bin:/bin
mkdir -p target
work=$(mktemp -d "$PWD/target/record-imports.XXXXXXXX")
export TMPDIR="$work"
dir=toolchain/maintainer/record-imports
gzip -dc toolchain/seed.c.gz > "$work/program.c"
digest=$(shasum -a 256 < "$work/program.c")
test "${digest%% *}" = "$(cat toolchain/seed.sha256)"
seed="$work/makoto-seed"
cc -std=c11 -O2 -Werror=return-type "$work/program.c" -o "$seed"
sh "$dir/build.sh" "$seed" "$work/dev" check
sh "$dir/bench.sh" "$seed" "$work/dev"
"$work/dev/compiler" < "$work/dev/compiler.input" > "$work/self.c"
cmp "$work/dev/compiler.c" "$work/self.c"
```

Use `sources` in place of `check` to stage only. The default `compile`
builds the regular compiler. The `check` mode adds the runtime contract
compiler and runs [test.sh](test.sh). To repeat the tests with both
binaries already present, run `sh "$dir/test.sh" "$seed" "$work/dev"`.

The tests compare exit status, diagnostics and complete C output, including
partial output on refusals. They exercise competing declarations, imports
in different sections, legacy mode, enums, malformed imports, private
fields and the fallback when 8,192 alias rows exhaust the optional index.
They also run the record index, module graph, indexed section and later
import suites. The last two commands compare the seed's translation of
the private compiler with its own translation of the same input.

[bench.sh](bench.sh) alternates the order of the two compilers across three
pairs. It retains the inputs, C outputs, diagnostics and macOS
`/usr/bin/time -lp` logs. It checks each translation against the first
baseline and runs the lexer tests. The measured operation is translating
Makoto to C. Generating fixtures, linking the emitted programs and running
them are outside the timed region.

## Measurements

On macOS arm64 with Apple Clang 21.0.0, the 32-worker case (288 imports)
retired 40.84% fewer instructions by median. The seven real diagnostics,
syntax and lexer test modules retired 13.51% fewer. With one worker after
2,048 extra functions the median rose 0.07%. The machine's load average
exceeded 300, so elapsed times varied widely. These measurements cover
the three inputs below. They do not establish full frontend performance.

| Input | Compiler | User seconds | System seconds | Elapsed seconds | Retired instructions |
| --- | --- | --- | --- | --- | --- |
| Dense, 30,763 bytes | Baseline | 0.14 / 0.16 / 0.15 | 0 / 0 / 0 | 1.33 / 1.21 / 1.10 | 2374331797 / 2376953396 / 2374286778 |
| Dense | Variant | 0.10 / 0.09 / 0.10 | 0 / 0 / 0 | 0.38 / 1.07 / 0.28 | 1404585541 / 1406186054 / 1404067519 |
| Sparse, 38,342 bytes | Baseline | 0.09 / 0.09 / 0.09 | 0 / 0 / 0 | 1.16 / 0.62 / 0.93 | 1471777473 / 1471002839 / 1471269507 |
| Sparse | Variant | 0.10 / 0.09 / 0.09 | 0 / 0 / 0 | 1.58 / 0.52 / 1.69 | 1472351066 / 1473727462 / 1471208025 |
| Syntax, 159,266 bytes | Baseline | 0.34 / 0.34 / 0.34 | 0.01 / 0.01 / 0.01 | 4.47 / 4.19 / 4.29 | 4894928264 / 4891279773 / 4893476719 |
| Syntax | Variant | 0.29 / 0.30 / 0.28 | 0 / 0.01 / 0.01 | 2.93 / 3.18 / 2.97 | 4231831222 / 4232223560 / 4234853937 |

All 18 translations exited successfully with empty diagnostics. The C
bytes matched for every run of each input. All four lexer tests passed.
Rebuilding the baseline from the digest-checked snapshot reproduced the
benchmark seed byte for byte. Translating the private compiler with both
the seed and the private compiler produced identical 9,371,247-byte C
files (SHA-256 `01049286cfa7e7ef27cf1ddbca48a95cbb2a9e33d8d186e559e096ec92e52869`).
