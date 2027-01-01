#!/bin/sh
# Independently exported S0 statements for indexed writes to record fields.
set -eu
if [ "$#" != 2 ]; then echo "usage: $0 DERIVE DRIVER" >&2; exit 2; fi
export LC_ALL=C
derive=$1
driver=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-indexed.XXXXXXXX")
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
pub struct Frame {
    pub used: usize,
    pub marks: [u64; 3],
}

pub fn set(x: &mut Frame, i: usize, bits: u64)
    requires i < 3
    ensures x.used == old(x).used
    ensures x.marks == old(x).marks.update(i, old(x).marks[i] | bits);

pub fn replace(x: &mut Frame, i: usize, bits: u64)
    requires i < 3
    ensures x.used == old(x).used
    ensures x.marks == old(x).marks.update(i, bits);

pub fn toggle(x: &mut Frame, i: usize, bits: u8)
    requires i < 3
    ensures x.used == old(x).used
    ensures x.marks == old(x).marks.update(i, old(x).marks[i] ^ (bits as u64));

example set(Frame { used: 1, marks: [13u64, 5, 17] } => Frame { used: 1, marks: [13u64, 7, 17] }, 1, 3);
example replace(Frame { used: 17, marks: [1u64, 2, 3] } => Frame { used: 17, marks: [1u64, 2, 1] }, 2, 1);
example toggle(Frame { used: 5, marks: [128u64, 4, 6] } => Frame { used: 5, marks: [65u64, 4, 6] }, 0, 193);
example set(Frame { used: 1, marks: [13u64, 5, 17] } => Frame { used: 1, marks: [13u64, 6, 17] }, 1, 3) != ();
SOURCE
cat > "$pkg/src/frames.mkt" <<'SOURCE'
pub fn set(x: &mut Frame, i: usize, bits: u64) {
    x.marks[i] |= bits;
}

pub fn replace(x: &mut Frame, i: usize, bits: u64) {
    x.marks[i] = bits;
}

pub fn toggle(x: &mut Frame, i: usize, bits: u8) {
    x.marks[i] ^= bits as u64;
}
SOURCE
pin=$work/pin
wire=$work/receipt
check_archives() {
    "$driver" lock "$pkg" > "$work/lock"
    printf 'makoto-seed/1 sha256:%s\n' "$1" | cmp - "$work/lock"
    printf 'makoto-source-model/51 archive-coverage-v264 sha256:%s sha256:%s sha256:%s 28\n' \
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
check_archives 68e5b623e56f5344f0155bfbf44df66fa15b4fea51619a0b97e07844544e19d1 \
    c1e3896e222426f0c6950e39e6ed3d590192f0ee368b8174522c49ec8c02be1c
sed 's@model/51 archive-coverage-v264@model/48 archive-coverage-v258@' "$pin" > "$work/old"
refuse 1 export-model-v1 "$pkg" "$work/old" --ordinary
rc=0
"$derive" archive-coverage-v250 "$work/ordinary" "$(cut -d: -f3 "$pin" | cut -d' ' -f1)" > "$work/prior" || rc=$?
test "$rc" = 3
grep -q '^total 28 .* open 6$' "$work/prior"
"$derive" source-model-v51 "$pkg" "$pin" > "$work/report"
grep -q '^total 28 .* indexed_frames 3 indexed_stores 1 indexed_bitwise 2 .*open 0$' "$work/report"
"$derive" source-model-candidate-v51 "$pkg" "$work/lock" > "$work/candidate"
cmp "$pin" "$work/candidate"
"$derive" issue-model-selections-v51 "$pkg" "$pin" > "$wire"
test "$(wc -l < "$wire")" -eq 28
awk -F '"' '/"method":110[012]}$/ {print "open", $12}' "$wire" > "$work/new"
grep '^open ' "$work/prior" | cmp - "$work/new"
check=source-model-selections-v51
for action in build build-checked; do
    "$derive" "$check" "$pkg" "$pin" "$wire" "--$action" > "$work/proved.c"
    "$driver" "$action-locked" "$pkg" "$work/lock" > "$work/locked.c"
    cmp "$work/locked.c" "$work/proved.c"
    "${CC:-cc}" -std=c11 -Werror=return-type -Werror=incompatible-pointer-types -DMAKOTO_TEST "$work/proved.c" -o "$work/test"
    "$work/test"
done
for edit in 's/"method":1100}/"method":1102}/' 's/"method":1102}/"method":1100}/' \
    's/"method":1101}/"method":1100}/' 's/"method":1102}/"method":900}/' \
    's/"method":1102}/"method":01102}/' '1d'; do
    sed "$edit" "$wire" > "$work/changed"
    refuse 1 "$check" "$pkg" "$pin" "$work/changed" --build-checked
done

# Bind a changed operation to its own source and archive. The
# bitwise postcondition only follows for the original update.
implementation=$pkg/src/frames.mkt
sed 's/|=/^=/' "$implementation" > "$work/mutated"
cp "$work/mutated" "$implementation"
refuse 1 "$check" "$pkg" "$pin" "$wire" --build
check_archives b1bbdb4a73fbba440b05d637867f526fb632df48c7abe4e247fb771653be7a5b \
    f4a499694c06d2692073ea034930c0e5f69509513328fa7db4ffb81fd5d82273
rc=0
"$derive" source-model-v51 "$pkg" "$pin" > "$work/report" || rc=$?
test "$rc" = 3
grep -Fxq 'open frames::set#s4.postcondition.2' "$work/report"
grep -q '^total 28 .* open 1$' "$work/report"
refuse 3 source-model-candidate-v51 "$pkg" "$work/lock"
refuse 1 issue-model-selections-v51 "$pkg" "$pin"
refuse 1 "$check" "$pkg" "$pin" "$wire" --build-checked
echo 'Verified indexed record stores and rejected a changed bitwise operation.'
