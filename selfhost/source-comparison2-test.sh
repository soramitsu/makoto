#!/bin/sh
# Independent S0 exports cover every definition, ordered ID and claim.
set -eu
if [ "$#" != 2 ]; then echo "usage: $0 DERIVE DRIVER" >&2; exit 2; fi
derive=$1
driver=$2
export LC_ALL=C
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-comparison-v29.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
candidate=source-model-candidate-v29
source=source-model-v29
lock=$work/lock
pin=$work/pin
check() {
    expected=$1
    shift
    rc=0
    "$derive" "$@" > "$work/out" 2> "$work/err" || rc=$?
    if [ "$rc" != "$expected" ]; then
        cat "$work/out" "$work/err" >&2
        echo "Expected $expected, got $rc for $*" >&2
        exit 1
    fi
    if [ "$rc" = 1 ] || [ "$rc" = 2 ] || { [ "$rc" = 3 ] && [ "$1" = "$candidate" ]; }; then
        test ! -s "$work/out"
    fi
}
reference() {
    printf 'makoto-source-model/29 archive-coverage-v220 sha256:%s sha256:%s sha256:%s %s\n' "$1" "$2" "$2" "$3" > "$pin"
}
incomplete() {
    "$driver" lock "$pkg" > "$lock"
    check 3 "$candidate" "$pkg" "$lock"
    grep -Fxq "open $1" "$work/err"
    check 3 "$source" "$pkg" "$pin"
    grep -Fxq "open $1" "$work/out"
    grep -q "^total $2 .* open [1-9]" "$work/out"
}
accepted() {
    "$driver" lock "$pkg" > "$lock"
    check 0 "$candidate" "$pkg" "$lock"
    cmp "$pin" "$work/out"
    check 0 "$source" "$pkg" "$pin"
    grep -q "^total $1 .* open 0$" "$work/out"
}
refused() {
    "$driver" lock "$pkg" > "$work/changed"
    check 1 "$candidate" "$pkg" "$work/changed"
}
pkg=$work/comparison
mkdir -p "$pkg/src"
body=$pkg/src/view.mkt
cat > "$pkg/Kamotsu.toml" <<'SOURCE'
[package]
name = "view"
version = "0.1.0"
edition = "2027"

[toolchain]
makoto = "0.2.0"
proof_profile = "makoto-linear/4"

[verification]
memory_safety = "required"
arithmetic_safety = "required"
functional_correctness = "required"
concurrency_safety = "required"
verified_dependencies = true
verified_codegen = false
allow_unproven_assumptions = false

[library]
modules = ["view"]
SOURCE
cat > "$pkg/src/view.spec.mkt" <<'SOURCE'
pub fn test(bytes: &[u8; 4]) -> bool
    ensures result == (bytes == [0u8; 4]);
SOURCE
cat > "$pkg/src/view.mkt" <<'SOURCE'
pub fn test(bytes: &[u8; 4]) -> bool {
    bytes == [0u8; 4]
}
SOURCE
reference 049917cf368ba4c649a435edc072c559ccde29827e61e82a27482d28aff70498 \
    21906c90b87057755d8cb20db63141dbc143c07838568c6f39db13ab9c890c00 1
accepted 1
check 1 source-model-candidate-v27 "$pkg" "$lock"
cp "$body" "$work/base"
sed 's@makoto-source-model/29@makoto-source-model/27@' "$pin" > "$work/wrong-profile"
check 1 "$source" "$pkg" "$work/wrong-profile"
for edit in 's/0u8/0u16/' \
    's/0u8/256/' \
    's/0u8; 4/0u8; 5/' \
    's/==/<=/'; do
    sed "$edit" "$work/base" > "$body"
    refused
done
# Negate only the executable comparison.
sed 's/==/!=/' "$work/base" > "$body"
check 1 "$source" "$pkg" "$pin"
reference 6630c0e1765d3ee17b1976bea8a4ebebde1123e89bf958bac51421aa61ea4147 \
    03911da640372ea0cfb8450cecd970bb15acce06f09d0afcb0d7a07c18432419 1
incomplete 'view::test#s2.postcondition.1' 1
cat > "$pkg/src/view.spec.mkt" <<'SOURCE'
pub fn quotient(n: usize) -> usize
    ensures result <= n;
SOURCE
cat > "$pkg/src/view.mkt" <<'SOURCE'
pub fn quotient(n: usize) -> usize {
    let mut k = n; k /= 10; return k;
}
SOURCE
reference c5c5f8c14c9293f5f052949a36e0e197d238c7c034131c1a847c501b7ae22ef5 \
    59789f3d037fad67b5933d291da2d78a16506493d2bb3d86c83b7f693b1718da 2
accepted 2
check 1 source-model-candidate-v27 "$pkg" "$lock"
cp "$body" "$work/quotient"
sed 's/let mut k/let k/' "$work/quotient" > "$body"
refused
sed 's/10/10u64/' "$work/quotient" > "$body"
refused
sed 's/10/0/' "$work/quotient" > "$body"
check 1 "$source" "$pkg" "$pin"
reference 6837e9e2fdd24fe8719994935f4709e5b282e3a48bbcba71222dfc47f6dbcf01 \
    5fbea1f894bb06fe7b1aa04a9d6ed04b37dd12f2b5eaa1f4cc320d8d780457ae 2
incomplete 'view::quotient#s2.div_zero.1' 2
cp "$work/quotient" "$body"
sed 's/result <= n/result == n/' "$pkg/src/view.spec.mkt" > "$work/false"
cp "$work/false" "$pkg/src/view.spec.mkt"
reference fe0a2f95cd68609fe30bc88750634695523b66ae5aca3b7be3e4e7fe5e335e09 \
    28f89df2aea87c5f031e37ee57120e5946dda3012d7aff93ce7d99e194c6276b 2
incomplete 'view::quotient#s4.postcondition.1' 2
cat > "$pkg/src/view.spec.mkt" <<'SOURCE'
pub fn quotient(n: u64) -> u64
    ensures result <= n;
SOURCE
cat > "$pkg/src/view.mkt" <<'SOURCE'
pub fn quotient(n: u64) -> u64 {
    let mut k = n / 10; while k > 0 invariant k <= n decreases k { k /= 10; } return k;
}
SOURCE
reference bf4488b4542d5cae8b4772c8ceb325cae1af10d749390ea00073018d46eefc78 \
    3f17ba4b5329aa21c5e262c3ce698ada8e4c7f92c7a7099ddc00b0e0c9a35ca6 6
accepted 6
echo 'Fixed byte comparison and unsigned division checks passed.'
