#!/bin/sh
# Independent S0 exports cover every definition, ordered ID and claim.
set -eu
if [ "$#" != 2 ]; then echo "usage: $0 DERIVE DRIVER" >&2; exit 2; fi
derive=$1
driver=$2
export LC_ALL=C
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-archive-v27.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
candidate=source-archive-candidate-v27
source=source-archive-v27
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
    printf 'makoto-source-archive/27 archive-coverage-v191 sha256:%s sha256:%s %s\n' "$1" "$2" "$3" > "$pin"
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
pkg=$work/projections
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
pub struct Cell { x0_left: u8, }
pub struct Other { x0_left: u16, }
pub struct Holder { next: Cell, }

spec fn read(left: Cell, right: Cell) -> int
    requires left.x0_left <= 255
    requires right.x0_left >= 0
{
    left.x0_left as int
}

spec fn identity(x: Cell) -> Cell { x }

spec fn peek(left: Cell, right: Cell) -> int {
    read(right, identity(left))
}

spec fn unwrap(item: Holder) -> int {
    read(item.next, item.next)
}

pub fn bumped(x: u8) -> u8
    requires x <= 254
    ensures result == x + 1;
example bumped(3) == 4;
example bumped(4) != 4;
SOURCE
cat > "$pkg/src/sample.mkt" <<'SOURCE'
pub fn bumped(x: u8) -> u8 {
    x + 1
}
SOURCE
reference cefdde1ef58f56e832b596c0c514fe77dcbd41ab264cce5319fe40b13ec1a47e \
    fb46981a50c936d918c204483933d196fb5d11f4703a8bc70c20dde5d789b713 13
accepted 13
check 1 source-archive-candidate-v26 "$pkg" "$lock"
check 1 "$source" "$pkg" "$lock"
check 2 "$candidate" "$pkg" "$lock" --build

# A projected field is resolved on the declared parameter, even when
# another type has a field with the same spelling. This profile rejects
# templates introducing their own binders.
spec=$pkg/src/sample.spec.mkt
cp "$spec" "$work/valid"
for edit in 's/x0_left: u8,/x0_left: u8, x0_left: u16,/' \
    's/requires right.x0_left/requires right.missing/' \
    's/fn peek(left: Cell, right: Cell)/fn peek(left: Cell, right: Other)/' \
    's/fn read(left: Cell, right: Cell)/fn read(left: Cell, left: Cell)/' \
    's/read(right, identity(left))/read(right, identity(missing))/' \
    's/requires left.x0_left/requires forall |i in 0..2| left.x0_left/' \
    's/requires left.x0_left/requires forall |left in 0..2| left.x0_left/'; do
    sed "$edit" "$work/valid" > "$spec"
    refused
done

# Swapping arguments changes the well-formedness obligations. A call
# argument is evaluated in the original scope of its caller.
sed 's/read(right, identity(left))/read(identity(left), right)/' "$work/valid" > "$spec"
check 1 "$candidate" "$pkg" "$lock"
check 1 "$source" "$pkg" "$pin"
reference ab16e94779f30297f5dd4a62430fcda6d7b0adeafef84d71ee258bb71979d879 \
    4cedeba97a5e2b3938ae556de1c2fd3e80a43f8b57322d097d8c476106427c18 13
accepted 13
sed 's/x0_left <= 255/x0_left < 255/' "$work/valid" > "$spec"
reference acff8b77a3a5c7d204f3f5328b36f7c6021efb2f620a6e0316069c3c4bfb26ce \
    2eded4940a6863d3bbe8ee04f590c8e3f294aba78d1bbe7f7ed4b0a621b65a47 13
incomplete 'sample::peek#d.spec_wf.1' 13
grep -Fxq 'open sample::unwrap#d.spec_wf.1' "$work/out"
sed 's/x0_left >= 0/x0_left >= 1/' "$work/valid" > "$spec"
reference 1cc00420bb0a89b434e29953ce1d47ece4b97db710d29f535930fd3faa754edb \
    b0ac0ebce6728c08c196f6d558ef816bca38fa64b115c6095ad6453920b0881d 13
incomplete 'sample::peek#d.spec_wf.2' 13
grep -Fxq 'open sample::unwrap#d.spec_wf.2' "$work/out"
cp "$work/valid" "$spec"

# A qualified enum value can end a guard. The next opening brace
# belongs to the if expression, never to a record initializer.
cat >> "$pkg/src/sample.spec.mkt" <<'SOURCE'

pub enum Direction { Up, Down, }
spec fn level(direction: Direction) -> int {
    if direction == Direction::Up { 1 } else { 0 }
}
SOURCE
cat >> "$pkg/src/sample.mkt" <<'SOURCE'

fn choose(direction: Direction) -> u8
    ensures result <= 1
{
    if direction == Direction::Up { 1u8 } else { 0u8 }
}
SOURCE
reference 7eb9d11e89af9d67c04b5cbd9a7a4b4a0f1cb2082a5ea7cf087d85caca9c1398 \
    7bfc283dd633a24276f42f1a8a70a001d5de15d229e860e7779595679bf33182 14
accepted 14
cp "$work/valid" "$spec"

# A qualified constructor and the local record deliberately share a
# name. Resolve the owner and require public, correctly typed fields.
sed 's/\["sample"\]/["sample", "labels"]/' "$pkg/Kamotsu.toml" > "$work/modules"
mv "$work/modules" "$pkg/Kamotsu.toml"
cat > "$pkg/src/labels.spec.mkt" <<'SOURCE'
pub struct Cell { pub n: u8, pub m: u16, }
pub fn mark(x: u8) -> u8
    ensures result == x;
example mark(5) == 5;
example mark(6) != 7;
SOURCE
cat > "$pkg/src/labels.mkt" <<'SOURCE'
pub fn mark(x: u8) -> u8 {
    x
}
SOURCE
cat > "$pkg/src/sample.mkt" <<'SOURCE'
pub fn bumped(x: u8) -> u8 {
    x + 1
}

fn pick(x: u8) -> u8
    ensures result <= 255
{
    let item = labels::Cell { n: x, m: 1u16 };
    item.n
}
SOURCE
reference 0b59af6cde800c1c13f2379f2ae2c9874c33662fb4ed297d8a7ef39a8ff6a376 \
    60874d24aab1eeea11afed9782802a9d0d574f587b632b22abbd3af7ae4cfef2 19
accepted 19
body=$pkg/src/sample.mkt
cp "$body" "$work/body"
for edit in 's/labels::Cell/unknown::Cell/' 's/labels::Cell/labels::Missing/' \
    's/labels::Cell/sample::Cell/' 's/m: 1u16/m: x/' \
    's/m: 1u16/n: 1u16/' 's/m: 1u16/unknown: 1u16/'; do
    sed "$edit" "$work/body" > "$body"
    refused
done
sed 's/ensures result <= 255/ensures result < 255/' "$work/body" > "$body"
reference c49002ec235eef2b62221cb9f0a26afa2087871ec889ab7ac39f4621af28d809 \
    568482913c4da7e1e27d8781ac8d0bfbc2d80cada11ee289375a97548bd90264 19
incomplete 'sample::pick#s2.postcondition.1' 19
cp "$work/body" "$body"

# Exercise the same constructor in result declarations, expected
# example values and implementation bodies.
cat >> "$pkg/src/sample.spec.mkt" <<'SOURCE'

pub fn cell() -> labels::Cell
    ensures result.n == 2
    ensures result.m == 1;
example cell() == labels::Cell { n: 2, m: 1 };
example cell() != labels::Cell { n: 3, m: 1 };
SOURCE
cat >> "$pkg/src/sample.mkt" <<'SOURCE'

pub fn cell() -> labels::Cell {
    labels::Cell { n: 2, m: 1 }
}
SOURCE
reference 084d1b327784bcb6f93c3cbafd481a71080bed4144b127bfcca74386b099d750 \
    02e8b2109b51a092f7a2fee04d8d63b5289616e8f90c115d8f08b5388d424aa9 25
accepted 25
cp "$spec" "$work/examples"
for edit in 's/cell() == labels::Cell/cell() == sample::Cell/' \
    's/n: 2, m: 1/n: 2, n: 1/' 's/n: 2, m: 1/n: 2/' \
    's/n: 2, m: 1/n: 256u8, m: 1/' 's/n: 2, m: 1/n: 2u16, m: 1/' \
    's/n: 2, m: 1/n: (2u16), m: 1/' 's/n: 2, m: 1/n: 1 + 1, m: 1/' \
    's/n: 2, m: 1/n: 256, m: 1/' 's/n: 2, m: 1/n: -1, m: 1/'; do
    sed "$edit" "$work/examples" > "$spec"
    refused
done
sed 's/cell() == labels::Cell { n: 2/cell() == labels::Cell { n: 1/' "$work/examples" > "$spec"
reference fbbee80cd3607feeb64afeda160a4bedfccf760a4987cac910caf7f8339d6c97 \
    62f0ca611a6f893d529680ae2a3c14d1b0ccba5f2de795efd0aaca7b98d20737 25
incomplete 'sample::@example3#d.example.2' 25
cp "$work/examples" "$spec"
sed 's/pub n: u8/n: u8/' "$pkg/src/labels.spec.mkt" > "$work/private"
mv "$work/private" "$pkg/src/labels.spec.mkt"
refused
echo 'Projected preconditions, qualified records and caller scope controls passed.'
