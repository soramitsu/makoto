#!/bin/sh
# Independent S0 exports cover every definition, ordered ID and claim.
set -eu
if [ "$#" != 2 ]; then echo "usage: $0 DERIVE DRIVER" >&2; exit 2; fi
derive=$1
driver=$2
export LC_ALL=C
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-archive-v24.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
candidate=source-archive-candidate-v24
source=source-archive-v24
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
    printf 'makoto-source-archive/24 archive-coverage-v185 sha256:%s sha256:%s %s\n' "$1" "$2" "$3" > "$pin"
}
incomplete() {
    "$driver" lock "$pkg" > "$lock"
    check 3 "$candidate" "$pkg" "$lock"
    grep -Fxq "open $1" "$work/err"
    check 3 "$source" "$pkg" "$pin"
    grep -Fxq "open $1" "$work/out"
    grep -q "^total $2 .* open [1-9]" "$work/out"
}
pkg=$work/snapshots
mkdir -p "$pkg/src"
cat > "$pkg/Kamotsu.toml" <<'SOURCE'
[package]
name = "binding_scope"
version = "0.1.0"
edition = "2027"

[toolchain]
makoto = "0.1.0"

[library]
modules = ["sample"]
SOURCE
cat > "$pkg/src/sample.spec.mkt" <<'SOURCE'
spec fn next_int(n: int) -> int
    requires 0 <= n
{
    n + 1
}
pub fn bumped(x: u8) -> u8
    requires x <= 254
    ensures result == x + 1;
example bumped(3) == 4;
example bumped(4) != 4;
SOURCE
cat > "$pkg/src/sample.mkt" <<'SOURCE'
pub fn bumped(x: u8) -> u8 {
    ghost let n = next_int(x as int);
    proof { assert n == next_int(x as int); }
    x + 1
}

fn unbox(input: Option<u8>) -> u8
    ensures result <= 255
{
    let value = match input {
        Some(y) => y,
        None => {
            proof { assert true; }
            return 0u8;
        }
    };
    value
}

fn snapshot() {
    let mut values = [2u8; 3];
    ghost let before = values;
    values[0] = 1;
    proof { assert before.len() == 3; }
}
SOURCE
reference 77882ae76de4e9d0e49341afc2c9c020917284d090b297397799465ef2e4d071 \
    66d2f0892ae9a08d1e7d4d907931d723d51503c24f65423570898d6f069d5482 16
"$driver" lock "$pkg" > "$lock"
check 0 "$candidate" "$pkg" "$lock"
cmp "$pin" "$work/out"
check 0 "$source" "$pkg" "$pin"
grep -q '^total 16 .* open 0$' "$work/out"
check 1 source-archive-candidate-v23 "$pkg" "$lock"
check 2 "$candidate" "$pkg" "$lock" --build
check 1 "$source" "$pkg" "$lock"

# A ghost integer cannot escape into executable code, introduce a
# duplicate binder or supply a machine value as a mathematical integer.
body=$pkg/src/sample.mkt
cp "$body" "$work/valid"
for edit in 's/^    x + 1$/    n as u8/' '/ghost let n =/p' \
    's/ghost let n = next_int(x as int)/ghost let n = next_int(n)/' \
    's/ghost let n =/ghost let mut n =/' 's/assert n ==/assert m ==/' \
    's/ghost let n = next_int(x as int)/ghost let n = next_int(x)/' \
    's/assert n == next_int(x as int)/assert n == next_int(x)/' \
    's/assert n == next_int(x as int)/assert x/'; do
    sed "$edit" "$work/valid" > "$body"
    "$driver" lock "$pkg" > "$work/changed"
    check 1 "$candidate" "$pkg" "$work/changed"
done
sed 's/ghost let n = next_int(x as int)/ghost let n = next_int(x as int - 1)/' "$work/valid" > "$body"
check 1 "$candidate" "$pkg" "$lock"
check 1 "$source" "$pkg" "$pin"
reference ce4bcc03c86c45ece238ef8a3c9e19801d0207e86c5bc075b3e6ce4dcf88297a \
    6cd0bd0ad533128f72561d12d824d765ea394fbb2f9fead188a843c42f59ea22 16
incomplete 'sample::bumped#s0.spec_wf.1' 16
sed 's/assert n ==/assert n !=/' "$work/valid" > "$body"
reference 38fe6f5ee32cd88c7185accaf0ddb66a0b698639055db3b6be74c4949f49b62d \
    663edc193f80e46fcc73476d804fa9390df6fa69da926d2fdb69ba0bd58a85bf 16
incomplete 'sample::bumped#s1.assert.1' 16
sed 's/assert true/assert false/' "$work/valid" > "$body"
reference 5dfad9b08bb939aa5b8d15f4c55f479ad053569a2231875e387768fc7de92578 \
    7800441b3047f21a64713af2a999ac72760cc94c7d1d949d7311478a175a19f0 16
incomplete 'sample::unbox#s2.assert.1' 16
sed 's/before.len() == 3/before.len() == 2/' "$work/valid" > "$body"
reference a7aea1aa06e2bb9a7f34a7e431de415f7226866ef538f869ea149c6ea9b6ec5e \
    56e9bcb5ac514abe22c3cf309706936780daf80ad28e1f678aa54caad009a85a 16
incomplete 'sample::snapshot#s4.assert.1' 16
echo 'Ghost integers, fixed snapshots and proof block controls passed.'
