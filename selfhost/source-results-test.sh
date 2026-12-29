#!/bin/sh
# Independent S0 exports cover every definition, ordered ID and claim.
set -eu
if [ "$#" != 2 ]; then echo "usage: $0 DERIVE DRIVER" >&2; exit 2; fi
derive=$1
driver=$2
export LC_ALL=C
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-results-v20.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
candidate=source-model-candidate-v20
source=source-model-v20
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
    printf 'makoto-source-model/20 archive-coverage-v202 sha256:%s sha256:%s sha256:%s %s\n' "$1" "$2" "$2" "$3" > "$pin"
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
pkg=$work/results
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
SOURCE
reference e477c17a37d5306a1f9dfb5e603c751bd406a25234402a6286e2c7a65214b2a3 \
    dc6cff65d5510c2a86676c9b77ac426a1e693de04e3fadc8082b864a190a9d53 7
accepted 7
check 1 source-model-candidate-v19 "$pkg" "$lock"
cp "$body" "$work/valid"
for edit in 's/Err(Mistake::Empty)/Ok(Mistake::Empty)/' \
    's/Err(Mistake::Empty)/Err(Mistake::Missing)/' \
    's/Err(Mistake::Empty)/Err()/' \
    's/Result<Pair, Mistake>/Result<Pair, Unknown>/' \
    's/Result<Pair, Mistake>/Result<Pair, Pair>/' \
    's/flag: 3/flag: 3u32/'; do
    sed "$edit" "$work/valid" > "$body"
    refused
done
sed 's/ensures is_ok(result) || !is_ok(result)/ensures false/' "$work/valid" > "$body"
check 1 "$source" "$pkg" "$pin"
reference d0089ff6266c9a7de9a596a0994730bf3d128168cdd2dab63052cddf4684e1ed \
    a3ea696351dcdc82b65888587b7d3c096aa3c4bb67f870ff3d22d98db8343841 7
incomplete 'view::decode#s4.postcondition.1' 7

# The private function above changes the domain of width's slice.
# Public examples below also check each synthetic constructor.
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
    ensures is_ok(result) ==> size == 0
    ensures is_err(result) ==> size == 0;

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
reference 65776b46f8d9daf22789f9c6397ff52d6b7450f93d991fca86d6ac634848b0b7 \
    cfdc5fda8e6786b22697cbdf9386baadfb9c5b7713860c560d6d7daea2c6446d 10
incomplete 'view::decode#s5.postcondition.1' 10
cp "$spec" "$work/public"
for edit in 's/is_ok(result)/is_ok(size)/' \
    's/is_err(result)/is_err()/' \
    's/flag: 3/flag: 3u32/' \
    's/flag: 3/flag: 256/' \
    's/flag: 3/flag: 3, flag: 3/' \
    's/\[1, 2\]/[1]/' \
    's/\[1, 2\]/[1u32, 2]/'; do
    sed "$edit" "$work/public" > "$spec"
    refused
done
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

pub fn decode(size: usize) -> Result<usize, Mistake>
    ensures is_ok(result) ==> size > 0
    ensures is_err(result) ==> size == 0;

example decode(0) == Err(Mistake::Empty);
example decode(1) == Ok(3usize);
example decode(0) != Ok(3usize);
SOURCE
cat > "$pkg/src/view.mkt" <<'SOURCE'
pub fn decode(size: usize) -> Result<usize, Mistake> {
    if size > 0 {
        return Ok(3usize);
    }
    Err(Mistake::Empty)
}
SOURCE
reference 6c401662ab451cc165fd44891530ba98b9a288954adfb5b4698d430d5988147d \
    286fc757764b3bce07dd09e3808ff30defaaaf9fbc5d0b7db31898d88b977c83 10
incomplete 'view::@example1#d.example.1' 10
sed 's/3usize/3u8/g' "$spec" > "$work/short"
cp "$work/short" "$spec"
refused
echo 'Result declarations, domains, constructors and tag checks passed.'
