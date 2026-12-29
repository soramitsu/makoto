#!/bin/sh
# Independent S0 exports cover every definition, ordered ID and claim.
set -eu
if [ "$#" != 2 ]; then echo "usage: $0 DERIVE DRIVER" >&2; exit 2; fi
derive=$1
driver=$2
export LC_ALL=C
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-matches-v21.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
candidate=source-model-candidate-v21
source=source-model-v21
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
    printf 'makoto-source-model/21 archive-coverage-v204 sha256:%s sha256:%s sha256:%s %s\n' "$1" "$2" "$2" "$3" > "$pin"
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
pkg=$work/matches
mkdir -p "$pkg/src"
body=$pkg/src/view.mkt
spec=$pkg/src/view.spec.mkt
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
#[derive(Copy)]
pub struct Pair {
    pub bytes: [u8; 2],
    pub flag: u8,
}

spec fn two(entries: Seq<u8>) -> bool {
    entries.len() == 2
}

#[derive(Copy)]
pub enum Mistake {
    Empty,
}

pub fn width(bytes: &[u8]) -> usize
    ensures result == bytes.len();

example width([1, 2]) == 2;
example width([]) != 2;
SOURCE
cat > "$pkg/src/view.mkt" <<'SOURCE'
pub fn width(bytes: &[u8]) -> usize {
    bytes.len()
}

fn decode(flag: bool) -> Result<Pair, Mistake>
    ensures is_ok(result) || !is_ok(result)
{
    if flag {
        return Ok(Pair { bytes: [1, 2], flag: 3 });
    }
    Err(Mistake::Empty)
}

fn read(flag: bool) -> u8
    ensures result == result
{
    let token: Pair = match decode(flag) {
        Ok(p) => p,
        Err(_) => { return 0; }
    };
    token.flag
}
SOURCE
reference 1ed5ec74551a0eeab1dc69c5303845d5236083be574b3f5df80b3364a6b84775 \
    1ef25a4525eb95dcd7e7b31231264cdd16745075f173e85821888330d393c2f9 9
accepted 9
check 1 source-model-candidate-v20 "$pkg" "$lock"
cp "$body" "$work/valid"
for edit in 's/Err(_) =>/Ok(q) =>/' \
    '/Err(_) =>/d' \
    's/Ok(p) => p/Ok(_) => p/' \
    's/Ok(p) => p/Ok(p) => missing/'; do
    sed "$edit" "$work/valid" > "$body"
    refused
done
sed 's/result == result/result == 255/' "$work/valid" > "$body"
check 1 "$source" "$pkg" "$pin"
reference b6ad0cef5ed6319c8e4b14c62a637bf64aace0eff52c09e9b5c177f65e524764 \
    55e5e3c72693c77d162140f20f8dfccc09b680f19004870d7b9e8f8b1cb85551 9
incomplete 'view::read#s3.postcondition.1' 9

# The second match introduces a fresh binder and a bounds obligation.
cat > "$pkg/src/view.spec.mkt" <<'SOURCE'
#[derive(Copy)]
pub struct Pair {
    pub bytes: [u8; 2],
    pub flag: u8,
}

spec fn two(entries: Seq<u8>) -> bool {
    entries.len() == 2
}

#[derive(Copy)]
pub enum Mistake {
    Empty,
}

pub fn decode(size: usize) -> Result<Pair, Mistake>
    ensures match result { Ok(p) => p.flag == 4, Err(_) => true, }
    ensures match result { Ok(p) => p.bytes[0] == 1, Err(_) => true, };

example decode(0) == Err(Mistake::Empty);
example decode(1) == Ok(Pair { bytes: [1, 2], flag: 3 });
example decode(0) != Ok(Pair { bytes: [1, 2], flag: 3 });
SOURCE
cat > "$pkg/src/view.mkt" <<'SOURCE'
pub fn decode(size: usize) -> Result<Pair, Mistake> {
    if size > 0 {
        return Ok(Pair { bytes: [1, 2], flag: 3 });
    }
    Err(Mistake::Empty)
}
SOURCE
reference ada52a00d237993bc9b695df85fce677a5cfc68a3da674b35493c69ab86c0778 \
    6d0fa2ffe93bcc89769e169666c475c3591e2fa4b6cc2c1299ee9afae696414d 11
incomplete 'view::decode#s5.postcondition.1' 11
cp "$spec" "$work/public"
for edit in 's/Err(_) =>/Ok(q) =>/' \
    's/, Err(_) => true,/,/' \
    's/Ok(p) =>/Ok(_) =>/' \
    's/p.flag/p.missing/' \
    's/p.bytes\[0\]/p.bytes[unknown]/'; do
    sed "$edit" "$work/public" > "$spec"
    refused
done
echo 'Result matches, branch binders and projection checks passed.'
