#!/bin/sh
# Independently exported S0 statements for direct shared borrows of nested array fields.
set -eu
if [ "$#" != 2 ]; then echo "usage: $0 DERIVE DRIVER" >&2; exit 2; fi
export LC_ALL=C
derive=$1
driver=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-shared-field.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
pkg=$work/frames
mkdir -p "$pkg/src"
cat > "$pkg/Kamotsu.toml" <<'SOURCE'
[package]
name = "frames"
version = "0.1.0"
edition = "2027"

[toolchain]
makoto = "0.2.0"
proof_profile = "makoto-linear/4"

[library]
modules = ["frames"]

[verification]
memory_safety = "required"
arithmetic_safety = "required"
functional_correctness = "required"
concurrency_safety = "required"
verified_dependencies = true
verified_codegen = false
allow_unproven_assumptions = false
SOURCE
cat > "$pkg/src/frames.spec.mkt" <<'SOURCE'
#[derive(Copy)]
pub struct Block {
    pub words: [u64; 2],
    pub count: u64,
}
#[derive(Copy)]
pub struct Packet {
    pub inner: Block,
    pub backup: Block,
}

pub fn load(p: &Packet) -> u64
    ensures result == p.inner.words[0];

pub fn select(p: &Packet) -> u64
    ensures result == p.backup.words[1];

example load(Packet { inner: Block { words: [11u64, 19], count: 0 }, backup: Block { words: [3u64, 5], count: 1 } }) == 11;
example select(Packet { inner: Block { words: [11u64, 19], count: 0 }, backup: Block { words: [3u64, 5], count: 1 } }) == 5;
SOURCE
cat > "$pkg/src/frames.mkt" <<'SOURCE'
fn first(words: &[u64; 2], count: u64) -> u64
    ensures result == words[0]
{
    words[0]
}

fn last(words: &[u64; 2]) -> u64
    ensures result == words[1]
{
    words[1]
}

pub fn load(p: &Packet) -> u64 {
    first(&p.inner.words, p.inner.count)
}

pub fn select(p: &Packet) -> u64 {
    last(&p.backup.words)
}
SOURCE
pin=$work/pin
wire=$work/receipt
check_archives() {
    "$driver" lock "$pkg" > "$work/lock"
    printf 'makoto-seed/1 sha256:%s\n' "$1" | cmp - "$work/lock"
    printf 'makoto-source-model/59 archive-coverage-v280 sha256:%s sha256:%s sha256:%s 14\n' \
        "$1" "$2" "$2" > "$pin"
    for mode in ordinary published; do
        "$derive" export-model-v1 "$pkg" "$pin" "--$mode" > "$work/$mode"
        test "$(shasum -a 256 < "$work/$mode" | cut -c1-64)" = "$2"
    done
    cmp "$work/ordinary" "$work/published"
}
refuse() {
    status=0
    expected=$1
    shift
    "$derive" "$@" > "$work/refused" 2> "$work/err" || status=$?
    test "$status" = "$expected"
    test ! -s "$work/refused"
}
check_archives 65b782b05e36a98739a741a6c1f9c5ecee5eb9ffd5111ee46bf715e4bc20ed6b \
    7e09fdbe0728efa6970715ad5c4834e0430d2caba02a54b9625d5a3b856120d4
sed 's@model/59 archive-coverage-v280@model/58 archive-coverage-v278@' "$pin" > "$work/old"
refuse 1 export-model-v1 "$pkg" "$work/old" --ordinary
# The words are borrowed. The count next to them is read by value.
"$derive" source-model-v59 "$pkg" "$pin" > "$work/report"
grep -q '^total 14 .* open 0$' "$work/report"
"$derive" source-model-candidate-v59 "$pkg" "$work/lock" > "$work/candidate"
cmp "$pin" "$work/candidate"
"$derive" issue-model-selections-v59 "$pkg" "$pin" > "$wire"
test "$(wc -l < "$wire")" -eq 14
check=source-model-selections-v59
for action in build build-checked; do
    "$derive" "$check" "$pkg" "$pin" "$wire" "--$action" > "$work/proved.c"
    "$driver" "$action-locked" "$pkg" "$work/lock" > "$work/locked.c"
    cmp "$work/locked.c" "$work/proved.c"
    "${CC:-cc}" -std=c11 -Werror=return-type -Werror=incompatible-pointer-types -DMAKOTO_TEST "$work/proved.c" -o "$work/test"
    "$work/test"
done
for edit in '1s/"method":[0-9][0-9]*}/"method":0}/' '1d' '1p'; do
    sed "$edit" "$wire" > "$work/changed"
    refuse 1 "$check" "$pkg" "$pin" "$work/changed" --build-checked
done

spec=$pkg/src/frames.spec.mkt
cp "$spec" "$work/original"
sed 's/result == p.inner.words\[0\]/result == p.backup.words[0]/' "$work/original" > "$spec"
refuse 1 "$check" "$pkg" "$pin" "$wire" --build
check_archives f22ffcb5ddbe692370ce40071bd8a1b1d14ad4ee6e4a9339a35e5a94c3e6bfd8 \
    1e0d73fbd72c4bfea236f070f83e709dd21034d425918d79a510d8c08433c0cb
rc=0
"$derive" source-model-v59 "$pkg" "$pin" > "$work/report" || rc=$?
test "$rc" = 3
grep -Fxq 'open frames::load#s2.postcondition.1' "$work/report"
grep -Fxq 'open frames::@example1#d.example.2' "$work/report"
grep -q '^total 14 .* open 2$' "$work/report"
refuse 3 source-model-candidate-v59 "$pkg" "$work/lock"
refuse 1 issue-model-selections-v59 "$pkg" "$pin"
refuse 1 "$check" "$pkg" "$pin" "$wire" --build-checked
cp "$work/original" "$spec"
implementation=$pkg/src/frames.mkt
cp "$implementation" "$work/impl"
for edit in 's/first(words: &\[u64; 2\]/first(words: \&[u64; 3]/' \
    's/first(words: &\[u64; 2\]/first(words: \&[usize; 2]/' \
    's/first(words: &\[u64; 2\]/first(words: [u64; 2]/' \
    's/first(&p.inner.words/first(\&mut p.inner.words/' \
    's/first(&p.inner.words/first(\&p.inner.missing/'; do
    sed "$edit" "$work/impl" > "$implementation"
    if cmp -s "$implementation" "$work/impl"; then exit 1; fi
    "$driver" lock "$pkg" > "$work/lock"
    refuse 1 source-model-candidate-v59 "$pkg" "$work/lock"
done
echo 'Verified nested array borrows and rejected a changed field, dimension, element type and loan.'
