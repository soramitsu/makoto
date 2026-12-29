#!/bin/sh
# Independently exported S0 statements for guarded record updates in an expanded call.
set -eu
if [ "$#" != 2 ]; then echo "usage: $0 DERIVE DRIVER" >&2; exit 2; fi
export LC_ALL=C
derive=$1
driver=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-guarded-field.XXXXXXXX")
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
pub struct Cell {
    pub flag: u8,
}
#[derive(Copy)]
pub struct Frame {
    pub item: Cell,
    pub tag: u8,
}
#[contract_model("sha256:8d14bc1315919ce3937396641c1e952af45ce85082adce04c819911ccdc444a6")]
pub fn reset(frame: &mut Frame, enabled: bool) -> bool
    ensures result == enabled
    ensures enabled ==> frame.item.flag == 1
    ensures !enabled ==> frame == old(frame);

pub fn run(frame: &mut Frame, enabled: bool) -> bool
    ensures result == enabled
    ensures enabled ==> frame.item.flag == 1;

example run(Frame { item: Cell { flag: 0 }, tag: 7 } => Frame { item: Cell { flag: 1 }, tag: 7 }, true) == true;
SOURCE
cat > "$pkg/src/frames.mkt" <<'SOURCE'
fn write(item: &mut Cell)
    ensures item.flag == 1
{
    item.flag = 1;
}

pub fn reset(frame: &mut Frame, enabled: bool) -> bool {
    if enabled {
        write(&mut frame.item);
    }
    enabled
}

pub fn run(frame: &mut Frame, enabled: bool) -> bool {
    let ok = reset(&mut frame, enabled);
    ok
}
SOURCE
pin=$work/pin
wire=$work/receipt
refuse() {
    status=0
    expected=$1
    shift
    "$derive" "$@" > "$work/refused" 2> "$work/err" || status=$?
    test "$status" = "$expected"
    test ! -s "$work/refused"
}
archives() {
    "$driver" lock "$pkg" > "$work/lock"
    printf 'makoto-seed/1 sha256:%s\n' "$1" | cmp - "$work/lock"
    printf 'makoto-source-model/58 archive-coverage-v278 sha256:%s sha256:%s sha256:%s 8\n' \
        "$1" "$2" "$3" > "$pin"
    "$derive" export-model-v1 "$pkg" "$pin" --ordinary > "$work/ordinary"
    "$derive" export-model-v1 "$pkg" "$pin" --published > "$work/published"
    test "$(shasum -a 256 < "$work/ordinary" | cut -c1-64)" = "$2"
    test "$(shasum -a 256 < "$work/published" | cut -c1-64)" = "$3"
    test "$2" != "$3"
    sed "s/$3/$2/" "$pin" > "$work/mismatched"
    refuse 1 export-model-v1 "$pkg" "$work/mismatched" --published
}
archives ee52a72528daa6c6e310c17c4b4ffac70a0d434b6846d82e049a9742d73ad097 \
    0a5b68f6599b2a3dd89cfb7678be790946fc1479763142189e4646ce7f1bd07a \
    1e27a361d0284807025b61d4610e8e4cc291d3ac3f8ef2425a294a1de6adadd9
sed 's@model/58 archive-coverage-v278@model/55 archive-coverage-v272@' "$pin" > "$work/old"
refuse 1 export-model-v1 "$pkg" "$work/old" --ordinary
rc=0
"$derive" archive-coverage-v250 "$work/ordinary" "$(shasum -a 256 < "$work/ordinary" | cut -c1-64)" > "$work/prior" || rc=$?
test "$rc" = 3
grep -q '^total 8 .* open 1$' "$work/prior"
grep -Fxq 'open frames::reset#s2.postcondition.2' "$work/prior"
"$derive" source-model-v58 "$pkg" "$pin" > "$work/report"
grep -q '^total 8 .* guarded_projections 1 .*open 0$' "$work/report"
"$derive" source-model-candidate-v58 "$pkg" "$work/lock" > "$work/candidate"
cmp "$pin" "$work/candidate"
"$derive" issue-model-selections-v58 "$pkg" "$pin" > "$wire"
test "$(wc -l < "$wire")" -eq 8
awk -F '"' '/"method":1170}$/ {print "open", $12}' "$wire" > "$work/new"
grep '^open ' "$work/prior" | cmp - "$work/new"
check=source-model-selections-v58
for action in build build-checked; do
    "$derive" "$check" "$pkg" "$pin" "$wire" "--$action" > "$work/proved.c"
    "$driver" "$action-locked" "$pkg" "$work/lock" > "$work/locked.c"
    cmp "$work/locked.c" "$work/proved.c"
    "${CC:-cc}" -std=c11 -Werror=return-type -Werror=incompatible-pointer-types -DMAKOTO_TEST "$work/proved.c" -o "$work/test"
    "$work/test"
done
for edit in 's/"method":1170}/"method":1}/' '/"method":1170}/d' '/"method":1170}/p'; do
    sed "$edit" "$wire" > "$work/changed"
    refuse 1 "$check" "$pkg" "$pin" "$work/changed" --build-checked
done

# Keep the same executable model, but ask for a different stored value.
# The written byte and the example can no longer be justified together.
spec=$pkg/src/frames.spec.mkt
sed 's/ensures enabled ==> frame.item.flag == 1/ensures enabled ==> frame.item.flag == 2/' "$spec" > "$work/changed"
cp "$work/changed" "$spec"
refuse 1 "$check" "$pkg" "$pin" "$wire" --build
archives dc025e92611803675634d837c87a07f04a4ef0c85f478977fc7037882fde9864 \
    d0eb9511adb93324575a31e10e81606a004a6758c091ce33094e237372749e82 \
    8fb1ba0e58d2ca83ec62f35bc9618fa9e6c0da851b672495baf5736a48c39b0c
rc=0
"$derive" source-model-v58 "$pkg" "$pin" > "$work/report" || rc=$?
test "$rc" = 3
grep -Fxq 'open frames::reset#s2.postcondition.2' "$work/report"
grep -Fxq 'open frames::@example1#d.example.2' "$work/report"
grep -q '^total 8 .* open 2$' "$work/report"
refuse 3 source-model-candidate-v58 "$pkg" "$work/lock"
refuse 1 issue-model-selections-v58 "$pkg" "$pin"
refuse 1 "$check" "$pkg" "$pin" "$wire" --build-checked
echo 'Verified guarded write-back and rejected the changed postcondition and altered evidence.'
