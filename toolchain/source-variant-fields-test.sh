#!/bin/sh
# The two example domains below project the payload of a Result error
# and a pair of different unsigned widths. Pins come from S0 in both
# programs, including the false postcondition in the second program.
set -eu
if [ "$#" != 2 ]; then echo "usage: $0 DERIVE DRIVER" >&2; exit 2; fi
export LC_ALL=C
derive=$1
driver=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-variant-fields.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
pkg=$work/reader
mkdir -p "$pkg/src"
cat > "$pkg/Kamotsu.toml" <<'MKT'
[package]
name = "reader"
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
modules = ["reader"]
MKT
cat > "$pkg/src/reader.spec.mkt" <<'MKT'
#[derive(Copy)]
pub enum Fault {
    Gap(usize),
    Input(u8, u16),
    Missing,
    Seen(bool),
}

pub fn keep(x: Fault) -> Fault
    ensures result == x;

pub fn reject(x: Fault) -> Result<usize, Fault>
    ensures is_err(result);

pub fn make(n: usize) -> Result<usize, Fault>
    ensures is_err(result);

example make(5) == Err(Fault::Gap(5));
example make(7) != Ok(7);

pub fn pair(a: u8, b: u16) -> Fault
    ensures result == Fault::Input(a, b);

example pair(2, 7) == Fault::Input(2, 7);
MKT
cat > "$pkg/src/reader.mkt" <<'MKT'
pub fn keep(x: Fault) -> Fault {
    return x;
}

pub fn reject(x: Fault) -> Result<usize, Fault> {
    return Err(x);
}

pub fn make(n: usize) -> Result<usize, Fault> {
    return Err(Fault::Gap(n));
}

pub fn pair(a: u8, b: u16) -> Fault {
    return Fault::Input(a, b);
}
MKT

pin=$work/pin
wire=$work/wire
bind() {
    "$driver" lock "$pkg" > "$work/lock"
    printf 'makoto-seed/1 sha256:%s\n' "$1" | cmp - "$work/lock"
    printf 'makoto-source-model/45 archive-coverage-v252 sha256:%s sha256:%s sha256:%s 10\n' \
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
coverage() {
    status=0
    digest=$(shasum -a 256 < "$2" | cut -c1-64)
    "$derive" "archive-coverage-v$1" "$2" "$digest" > "$work/current" || status=$?
    test "$status" = 3
    grep '^open ' "$work/current" > "$work/missing"
}
bind 7c8d4bbdfa2f94d40c6274bb7bc422d49768d17c0fc91377514a8db9645dc573 \
    62bea16229c1098e2d6af459d247b13d1d7366038e5801da01fbef1a047ae617
printf 'open reader::@example%s#d.example.1\n' 1 3 > "$work/expected"
coverage 250 "$work/ordinary"
cmp "$work/expected" "$work/missing"

"$derive" source-model-v45 "$pkg" "$pin" > "$work/report"
grep -q '^total 10 .* variant_fields 2 .*open 0$' "$work/report"
"$derive" source-model-candidate-v45 "$pkg" "$work/lock" > "$work/candidate"
cmp "$pin" "$work/candidate"
"$derive" issue-model-selections-v45 "$pkg" "$pin" > "$wire"
test "$(wc -l < "$wire")" -eq 10
awk -F '"' '/"method":1040}$/ {print "open", $12}' "$wire" | cmp - "$work/expected"
check=source-model-selections-v45
"$derive" "$check" "$pkg" "$pin" "$wire" > "$work/verified"
sed 's@model/45 archive-coverage-v252@model/44 archive-coverage-v250@' "$pin" > "$work/old"
refuse 1 source-model-selections-v44 "$pkg" "$work/old" "$wire"
for edit in 's/"method":1040}/"method":1035}/' 's/"method":1040}/"method":1041}/' \
    's/"method":1040}/"method":01040}/' '1d'; do
    sed "$edit" "$wire" > "$work/changed"
    cmp -s "$wire" "$work/changed" && exit 1
    refuse 1 "$check" "$pkg" "$pin" "$work/changed" --build
done

# Change definitions and claims independently. Recompute the digest
# so that an incorrect field still has to fail the proof check itself.
for edit in 's/\.v_Gap _ => (0 : Int)/.v_Gap _ => (1 : Int)/' \
    's/\.v_Input _ p1 => p1/.v_Input _ p1 => (0 : Int)/' \
    's/\.v_Err p0 => p0/.v_Err p0 => p1/' \
    's/field_Fault_1_1 (MakotoPkg/field_Fault_0_0 (MakotoPkg/g' \
    's/field_Fault_1_1 (MakotoPkg/field_Fault_1_9 (MakotoPkg/g' \
    's/(65535 : Int)/(6 : Int)/g' \
    's/\.v_Input (2 : Int) (7 : Int)/.v_Input (2 : Int) (65536 : Int)/g'; do
    sed "$edit" "$work/ordinary" > "$work/altered"
    cmp -s "$work/ordinary" "$work/altered" && exit 1
    coverage 252 "$work/altered"
    grep -Fxf "$work/expected" "$work/missing" > /dev/null
done
for action in build build-checked; do
    "$derive" "$check" "$pkg" "$pin" "$wire" "--$action" > "$work/proved.c"
    "$driver" "$action-locked" "$pkg" "$work/lock" > "$work/locked.c"
    cmp "$work/locked.c" "$work/proved.c"
    "${CC:-cc}" -std=c11 -Werror=return-type -Werror=incompatible-pointer-types -DMAKOTO_TEST "$work/proved.c" -o "$work/test"
    "$work/test"
done
sed 's/return Fault::Input(a, b)/return Fault::Input(a, 0)/' "$pkg/src/reader.mkt" > "$work/incorrect"
cp "$work/incorrect" "$pkg/src/reader.mkt"
refuse 1 "$check" "$pkg" "$pin" "$wire" --build
bind 9d44a8f72f9141529f97d2dbfee99eb921f8fb45b594a6150c1cc0d5f961e6d6 \
    ff5637fa197de46cc89cb1bb563b55ce83e01a302ee2247e6c67c04744ef7e1f
rc=0
"$derive" source-model-v45 "$pkg" "$pin" > "$work/report" || rc=$?
test "$rc" = 3
grep -Fxq 'open reader::pair#s1.postcondition.1' "$work/report"
grep -q '^total 10 .* open 1$' "$work/report"
refuse 3 source-model-candidate-v45 "$pkg" "$work/lock"
refuse 1 issue-model-selections-v45 "$pkg" "$pin"
refuse 1 "$check" "$pkg" "$pin" "$wire" --build-checked
echo 'Verified both enum projections and both builds. Rejected changed evidence, declarations, fields and the false postcondition.'
