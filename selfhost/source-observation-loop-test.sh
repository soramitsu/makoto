#!/bin/sh
# Independent S0 exports cover every definition, ordered ID and claim.
set -eu
if [ "$#" != 2 ]; then echo "usage: $0 DERIVE DRIVER" >&2; exit 2; fi
derive=$1
driver=$2
export LC_ALL=C
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-batch-v31.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
pkg=$work/batch
mkdir -p "$pkg/src"
body=$pkg/src/batch.mkt
pin=$work/pin
cat > "$pkg/Kamotsu.toml" <<'TOML'
[package]
name = "batch"
version = "0.1.0"
edition = "2027"

[toolchain]
makoto = "0.2.0"
proof_profile = "makoto-linear/4"

[library]
modules = ["batch"]

[verification]
memory_safety = "required"
arithmetic_safety = "required"
functional_correctness = "required"
concurrency_safety = "required"
verified_dependencies = true
verified_codegen = false
allow_unproven_assumptions = false
TOML
cat > "$pkg/src/batch.spec.mkt" <<'SOURCE'
#[contract_model("sha256:adbe61438027655118c054d9ba241311fa841b379047df051a8f6d8cfff87b29")]
pub fn fill(out: &mut [u8]) -> Option<usize>
    ensures result == (if out.len() < 5 { None } else { Some(5usize) })
    ensures result == None ==> out == old(out);
example fill([7] => [7]) == None;
example fill([0u8; 5] => b"bytes") != None;
SOURCE
cat > "$body" <<'SOURCE'
pub fn fill(out: &mut [u8]) -> Option<usize> {
    if out.len() < 5 { return None; }
    let sample = b"bytes";
    let mut j: usize = 0;
    while j < sample.len()
        decreases sample.len() - j
    {
        out[j] = sample[j];
        j += 1;
    }
    Some(sample.len())
}

#[test]
fn contents() {
    let mut out = [0u8; 16];
    let got = fill(&mut out);
    let expected = b"bytes";
    let mut i: usize = 0;
    let length = expected.len();
    assert got == Some(length);
    while i < expected.len()
        decreases expected.len() - i
    {
        assert out[i] == expected[i];
        i += 1;
    }
    let mut small = [9u8; 3];
    let refused = fill(&mut small);
    assert refused == None && small == [9u8; 3];
}
SOURCE
reject() {
    rc=0
    "$derive" "$@" > "$work/rejected" 2> "$work/errors" || rc=$?
    test "$rc" = 1 && test ! -s "$work/rejected"
}
archives() {
    "$driver" lock "$pkg" > "$work/lock"
    grep -Fxq "makoto-seed/1 sha256:$1" "$work/lock"
    printf 'makoto-source-model/31 archive-coverage-v224 sha256:%s sha256:%s sha256:%s 19\n' "$1" "$2" "$3" > "$pin"
    "$derive" export-model-v1 "$pkg" "$pin" --ordinary > "$work/ordinary"
    "$derive" export-model-v1 "$pkg" "$pin" --published > "$work/published"
    test "$(shasum -a 256 < "$work/ordinary" | cut -d' ' -f1)" = "$2"
    test "$(shasum -a 256 < "$work/published" | cut -d' ' -f1)" = "$3"
    printf 'makoto-source-model/31 archive-coverage-v224 sha256:%s sha256:%s sha256:%s 19\n' "$1" "$3" "$2" > "$work/swapped"
    reject export-model-v1 "$pkg" "$work/swapped" --published
}
archives 2a4e370580c25e30e3ba1d3bc48f423a6bc79daead15a9901353ec1ea991d74a \
    e3803123e7cfdd8f085547e0a91092cf85af37f187e1850d3532b23aa7789d6a \
    d123747d56688184e0bf12f1e5814df3eba5cf0ee562824ed2fc01a9133fdfba
sed 's@model/31 archive-coverage-v224@model/29 archive-coverage-v220@' "$pin" > "$work/old"
reject export-model-v1 "$pkg" "$work/old" --published
sed 's/let expected = b"bytes";/let expected = b"bytex";/' "$body" > "$work/wrong"
cp "$work/wrong" "$body"
reject export-model-v1 "$pkg" "$pin" --ordinary
archives 8a28edb67d05b49b8adacfeb86284b9fa00e853eec1adfb3b859120da6f96f51 \
    997d4c8aab3f2722e962e72769c1047ba61a703e6e14e73a93c6106330a517cd \
    08e4c903eb3984ae017659c28382b186b09a09eacdc64b7b1bd72d23e612cfd8
rc=0
"$derive" source-model-v31 "$pkg" "$pin" > "$work/coverage" || rc=$?
test "$rc" = 3
grep -Fxq 'open batch::contents#s10.assert.1' "$work/coverage"
grep -q '^total 19 .* open [1-9]' "$work/coverage"
rc=0
"$derive" source-model-candidate-v31 "$pkg" "$work/lock" > "$work/receipt" 2> "$work/diagnostic" || rc=$?
test "$rc" = 3
test ! -s "$work/receipt"
grep -Fxq 'open batch::contents#s10.assert.1' "$work/diagnostic"
