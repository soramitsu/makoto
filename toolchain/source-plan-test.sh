#!/bin/sh
# Independent S0 exports cover every definition, ordered ID and claim.
set -eu
if [ "$#" != 2 ]; then echo "usage: $0 DERIVE DRIVER" >&2; exit 2; fi
derive=$1
driver=$2
export LC_ALL=C
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-plan-v36.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
pkg=$work/mixed
mkdir -p "$pkg/src"
body=$pkg/src/check.spec.mkt
pin=$work/pin
cat > "$pkg/Kamotsu.toml" <<'SOURCE'
[package]
name = "check"
version = "0.1.0"
edition = "2027"

[toolchain]
makoto = "0.2.0"
proof_profile = "makoto-linear/4"

[library]
modules = ["check"]

[verification]
memory_safety = "required"
arithmetic_safety = "required"
functional_correctness = "required"
concurrency_safety = "required"
verified_dependencies = true
verified_codegen = false
allow_unproven_assumptions = false
SOURCE
cat > "$pkg/src/check.spec.mkt" <<'SOURCE'
#[contract_model("sha256:d67e8f5c76e67277952ac20cae84c776e4f3480618d2319ea7a6f01d7da8c9b3")]
pub fn accepts(value: u8, enabled: bool) -> bool
    ensures result == (enabled && value < 10);
example accepts(7, true) == true;
example accepts(7, false) != true;
pub fn forward(input: u8, active: bool) -> bool
    ensures result == (active && input < 10);
example forward(10, true) == false;
example forward(9, true) != false;
pub fn both(left: u8, right: u8) -> bool
    ensures result == (left < 10 && right < 10);
example both(0, 9) == true;
example both(8, 10) != true;
SOURCE
cat > "$pkg/src/check.mkt" <<'SOURCE'
fn small(n: u8) -> bool {
    n < 10
}

pub fn accepts(value: u8, enabled: bool) -> bool {
    if !enabled || !small(value) { return false; }
    true
}

pub fn forward(input: u8, active: bool) -> bool {
    accepts(input, active)
}

pub fn both(left: u8, right: u8) -> bool {
    let a = accepts(left, true);
    let b = accepts(right, true);
    a && b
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
    printf 'makoto-source-model/36 archive-coverage-v234 sha256:%s sha256:%s sha256:%s 16\n' "$1" "$2" "$3" > "$pin"
    "$derive" export-model-v1 "$pkg" "$pin" --ordinary > "$work/ordinary"
    "$derive" export-model-v1 "$pkg" "$pin" --published > "$work/published"
    test "$(shasum -a 256 < "$work/ordinary" | cut -d' ' -f1)" = "$2"
    test "$(shasum -a 256 < "$work/published" | cut -d' ' -f1)" = "$3"
    printf 'makoto-source-model/36 archive-coverage-v234 sha256:%s sha256:%s sha256:%s 16\n' "$1" "$3" "$2" > "$work/swapped"
    reject export-model-v1 "$pkg" "$work/swapped" --published
}
archives d8b1baab1c0420af7a72c396d3b30090bc1a2c2c3b0ef20e6d500ac637e094b0 \
    8420b66b3ce778c0a2c958c67a02d025a44ee9a556d4f97a10d58a12f3163f81 \
    718f6a98b003aad6147836f7370aed0050deed6d8b1fd979b36205ef6111de76
sed 's@model/36 archive-coverage-v234@model/34 archive-coverage-v230@' "$pin" > "$work/old"
reject export-model-v1 "$pkg" "$work/old" --published
sed 's/result == (left/result != (left/' "$body" > "$work/wrong"
cp "$work/wrong" "$body"
reject export-model-v1 "$pkg" "$pin" --ordinary
archives fe438d073db96570c06792e5fa4667971a13d3e2f9fb4a8d13c400d7878d5b1c \
    90f94227bce0990528edfa03f512c9a2710863ab6f4b6d7116e487056eb29571 \
    1193865ad3860e43d6aa70cae36465f91f50a065aad8f4717c165b5d68b7d952
rc=0
"$derive" source-model-v36 "$pkg" "$pin" > "$work/coverage" || rc=$?
test "$rc" = 3
grep -Fxq 'open check::both#s7.postcondition.1' "$work/coverage"
grep -q '^total 16 .* open [1-9]' "$work/coverage"
rc=0
"$derive" source-model-candidate-v36 "$pkg" "$work/lock" > "$work/receipt" 2> "$work/diagnostic" || rc=$?
test "$rc" = 3
test ! -s "$work/receipt"
grep -Fxq 'open check::both#s7.postcondition.1' "$work/diagnostic"
