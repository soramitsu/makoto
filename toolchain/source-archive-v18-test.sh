#!/bin/sh
# Independent S0 exports cover every definition, ordered ID and claim.
set -eu
if [ "$#" != 2 ]; then echo "usage: $0 DERIVE DRIVER" >&2; exit 2; fi
derive=$1
driver=$2
export LC_ALL=C
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-archive-v18.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
candidate=source-archive-candidate-v18
source=source-archive-v18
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
    printf 'makoto-source-archive/18 archive-coverage-v173 sha256:%s sha256:%s %s\n' "$1" "$2" "$3" > "$pin"
}
incomplete() {
    "$driver" lock "$pkg" > "$lock"
    check 3 "$candidate" "$pkg" "$lock"
    grep -Fxq "open $1" "$work/err"
    check 3 "$source" "$pkg" "$pin"
    grep -Fxq "open $1" "$work/out"
    grep -q "^total $2 .* open [1-9]" "$work/out"
}
pkg=$work/arrays
mkdir -p "$pkg/src"
cat > "$pkg/Kamotsu.toml" <<'SOURCE'
[package]
name = "array_heads"
version = "0.1.0"
edition = "2027"

[toolchain]
makoto = "0.1.0"

[library]
modules = ["sample"]
SOURCE
cat > "$pkg/src/sample.spec.mkt" <<'SOURCE'
pub fn value(x: u8) -> u8
    ensures result == x;
example value(7) == 7;
example value(8) != 9;
SOURCE
cat > "$pkg/src/sample.mkt" <<'SOURCE'
fn cells(x: u8) -> [u8; 2]
    ensures result.len() == 2
{
    [(x + 0), 7]
}

pub fn value(x: u8) -> u8 {
    let pair = cells(x);
    assert pair.len() == 2;
    x
}
SOURCE
reference 7252e97b679769e00942c20ff6d416df39aa0060b4fae986c3658c3209bb22c8 \
    289a2c14bf24264b78b8451643e89acae258d99e85c7d73b13aff7e0b0e4a8e9 8
"$driver" lock "$pkg" > "$lock"
check 0 "$candidate" "$pkg" "$lock"
cmp "$pin" "$work/out"
check 0 "$source" "$pkg" "$pin"
grep -q '^total 8 .* open 0$' "$work/out"
check 1 source-archive-candidate-v17 "$pkg" "$lock"
check 2 "$candidate" "$pkg" "$lock" --build
check 1 "$source" "$pkg" "$lock"

# The declared length and element type still apply to computed arrays.
body=$pkg/src/sample.mkt
cp "$body" "$work/valid"
for edit in 's/), 7\]/)]/' 's/), 7\]/), 7, 8]/' 's/), 7\]/), false]/'; do
    sed "$edit" "$work/valid" > "$body"
    "$driver" lock "$pkg" > "$work/changed"
    check 1 "$candidate" "$pkg" "$work/changed"
done

# Retain arithmetic obligations from the first element and the final length.
sed 's/(x + 0)/(x + 1)/' "$work/valid" > "$body"
check 1 "$candidate" "$pkg" "$lock"
check 1 "$source" "$pkg" "$pin"
reference 99922b3e064c1870d6184572cedf800bd78f2cfdd4686b83ea9b1a7b31b74206 \
    eb94b9d5583823a598880717ae1787d63232c3fc88bdf617ba23f900d6959761 8
incomplete 'sample::cells#s0.overflow.1' 8
sed 's/result.len() == 2/result.len() == 3/' "$work/valid" > "$body"
reference 3ec1f6e4f235dd2251860c41e4ca998e12de92520691ebb4e24223dd6edecbc3 \
    c161904645e97cd22ebe1293d8d17262c45a853c933592c5d9422d850848cb1d 8
incomplete 'sample::cells#s2.postcondition.1' 8

# A Boolean local is a value even when its initializer is a proposition.
# The pattern binder is introduced before the let using the same spelling.
cat > "$pkg/src/sample.spec.mkt" <<'SOURCE'
spec fn bounded(n: int, good: bool) -> bool
    requires 0 <= n
    decreases n
{
    if n == 0 { good } else {
        let ok = if good { true } else { false };
        let nonnegative = forall |k in 0..n| k >= 0;
        let near = ok || (1 <= n <= 10);
        nonnegative && near && bounded(n - 1, near)
    }
}

pub fn value(x: u8) -> u8
    ensures result == x;
example value(7) == 7;
example value(8) != 9;
SOURCE
cat > "$pkg/src/sample.mkt" <<'SOURCE'
fn pick(x: u8) -> Option<u8>
    ensures result == Some(x)
{
    Some(x)
}

pub fn value(x: u8) -> u8 {
    let v = match pick(x) {
        Some(v) => v,
        None => { return x; }
    };
    assert v <= 255;
    x
}
SOURCE
reference 98787c584c3daa6a5bb8b97469300edc13527915b1505bbc400f51c2e7c9acc6 \
    c40bdd25fb6d353c4f715cca4c2cc0c5186b43a361b204a080367ffecfabc28c 10
"$driver" lock "$pkg" > "$lock"
check 0 "$candidate" "$pkg" "$lock"
cmp "$pin" "$work/out"
check 0 "$source" "$pkg" "$pin"
grep -q '^total 10 .* open 0$' "$work/out"
cp "$body" "$work/pattern"
sed 's/v <= 255/v < 255/' "$work/pattern" > "$body"
reference 06ed09c374441513efefa0d4265cb9298ab8556e788ce2ebf4ae86b1d065edcd \
    e4bf99d5bc3bd3a88a9b64df7597e42ad1d1ec3fbe27fef9fa891da08a236359 10
incomplete 'sample::value#s5.assert.1' 10
mv "$work/pattern" "$body"
spec=$pkg/src/sample.spec.mkt
mv "$spec" "$work/countdown"
sed 's/bounded(n - 1/bounded(n + 1/' "$work/countdown" > "$spec"
reference 76ecf41d93c375a5241bf765cd867f0cd0ccd48cd86c40cbfedefd5f46b2031b \
    baba521cd75bb5ea2be6e5a775cd6c5d22fe891d49c78a95d5faf83a5c75fc49 10
incomplete 'sample::bounded#d.termination.1' 10
echo 'Computed arrays, scoped local bindings and rejection controls passed.'
