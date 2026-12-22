# An indirect call across two macOS images

[The native checker](src/main.mkt) passes two complete, unedited
`dyld_info` listings to the existing [stack walker](../../learn-stack-walk/README.md).
It checks a precise deployment hypothesis. The comparator supplied to
libc’s `_bsearch` must resolve to either `_xmlStrcmp` or `_xmlStrcasecmp`
in libxml2. These are the only two targets in the plan. The ordinary
lookup must use a suitable representation of NUL-terminated byte keys
and records, ordered according to the selected comparator.

On this macOS ARM64 host, `_bsearch` saves the incoming fifth argument
from `x4` in `x19`, then calls it via `blraaz x19` at
`0x1805ace00`. The caller retains 64 bytes. Both callback implementations
are leaves with zero additional SP displacement. The strict graph
includes all three bodies, one indirect call, a two-way choice and
75 normalized instructions including the choice rows. It has zero
unresolved calls, tail transfers or terminal sites. The peak displacement
is **64 bytes** for any number of iterations under this binding.

| Image | UUID |
| --- | --- |
| libsystem_c.dylib | `1073F573-2C72-3B53-9CE3-D1EAAB29CE72` |
| libxml2.2.dylib | `0D106F31-B989-3799-BE98-0E55E9782161` |

The program analyzes machine instructions. It does not register a C
comparator, run the search, or establish what another process passed
as its fifth argument. Calling convention, valid inputs, authenticated
transfers landing on the declared targets, image identity and the
disassembler remain assumptions. If a deployment uses a thunk or an
additional callback, include its code and recheck before using the
bound. No finite budget is assigned to an unknown callback.

## Replay on macOS ARM64

Use the Makoto repository root with the 0.2 tools on PATH. The program
accepts up to 16 MiB of input. It reads the combined file once, then
times the two graph solvers without file I/O.

```sh
set -e
work=$(mktemp -d)
export KAMOTSU_EVIDENCE_CACHE=off ELAN_HOME="$work/no-elan"
for part in learn-stack-bound learn-stack-walk learn-stack-plugins/external; do
    mkdir -p "$work/$part"
    cp -R "examples/$part/src" "examples/$part/Kamotsu.toml" "$work/$part/"
done
p="$work/learn-stack-plugins/external"
dyld_info -arch arm64e -uuid -disassemble /usr/lib/system/libsystem_c.dylib > "$work/c.txt"
dyld_info -arch arm64e -uuid -disassemble /usr/lib/libxml2.2.dylib > "$work/xml.txt"
cat "$work/c.txt" "$work/xml.txt" > "$work/all.txt"
kamotsu --package "$p" check
kamotsu --package "$p" proof-coverage --report "$work/coverage.json"
kamotsu --package "$p" test --native --sanitize
kamotsu --package "$p" build --release --native-proofs --unreviewed
bin="$p/target/release/crossbench"
printf '%s\n' '[capabilities]' 'allow = ["io", "alloc", "env", "fs", "time"]' > "$work/policy.toml"
kamotsu --package "$p" verify --policy "$work/policy.toml" --unreviewed "$bin.ofuda" "$bin"
shasum -a 256 "$bin" "$bin.ofuda" > "$work/release.sha256"
kamotsu --package "$p" build --release --locked --native-proofs --unreviewed
shasum -a 256 -c "$work/release.sha256"
if "$bin" "$work/c.txt"; then exit 1; fi
if "$bin" "$work/xml.txt"; then exit 1; fi
for i in 1 2 3 4 5; do
    "$bin" "$work/all.txt" > "$work/round-$i.txt" || exit 1
done
```

On the two images above the combined file had 15,172,094 bytes.
Each single-image check failed as expected. The checker also reruns
the graph with an unknown comparator and refuses a successful
certification of that incomplete graph.

The benchmark alternates between scanning all rows and using the
sparse list of transfer edges. It checks both reports against an
untimed reference, including the number of open sites. Across 30 pairs
on an Apple M2 Ultra, the median was 6.5 ms for both methods. The
median paired ratio was 1.00. Sparse won 11 pairs, tied seven and lost
12. Scheduling noise was large compared with the tiny graph. This
measurement gives no reason to favor one solver for this workload.

The local unreviewed release and verification replayed all 2,491
obligations. A locked rebuild reproduced both executable and Ofuda.
The 125 tests and examples agreed in the interpreter, native build,
ASan and TSan.
