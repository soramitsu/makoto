#!/bin/sh
# Wide arithmetic, checked narrowing and conditional specifications.
# S0 provides both pins independently, including the wrong rounding.
set -eu
if [ "$#" != 2 ]; then echo "usage: $0 DERIVE DRIVER" >&2; exit 2; fi
export LC_ALL=C
derive=$1
driver=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-length-arithmetic.XXXXXXXX")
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
pub fn padded(n: usize) -> u128
    ensures result as int == (((n as int) + 4) / 5) * 8;

pub fn narrow(w: u128) -> Option<usize>
    ensures match result {
        Some(n) => n == w as int,
        None => w as int > 18446744073709551615,
    };

pub spec fn blocks(n: int) -> int { ((n + 4) / 5) * 8 }
pub spec fn digits(n: int) -> int { (8 * n + 4) / 5 }
pub spec fn storage_len(n: int, pad: bool) -> int {
    if pad { blocks(n) } else { digits(n) }
}

pub fn width(n: usize, pad: bool) -> u128
    ensures result as int == storage_len(n as int, pad);

pub fn amount(n: usize, pad: bool) -> Option<usize>
    ensures match result {
        Some(m) => m == storage_len(n as int, pad),
        None => storage_len(n as int, pad) > 18446744073709551615,
    };
MKT
cat > "$pkg/src/reader.mkt" <<'MKT'
pub fn padded(n: usize) -> u128 {
    let w = n as u128;
    (w + 4) / 5 * 8
}

pub fn narrow(w: u128) -> Option<usize> {
    if w > 18446744073709551615 {
        return None;
    }
    Some(w as usize)
}

pub fn width(n: usize, pad: bool) -> u128 {
    let w = n as u128;
    if pad {
        return (w + 4) / 5 * 8;
    }
    (8 * w + 4) / 5
}

pub fn amount(n: usize, pad: bool) -> Option<usize> {
    let w = width(n, pad);
    if w > 18446744073709551615 {
        return None;
    }
    Some(w as usize)
}
MKT

pin=$work/pin
wire=$work/wire
bind() {
    "$driver" lock "$pkg" > "$work/lock"
    printf 'makoto-seed/1 sha256:%s\n' "$1" | cmp - "$work/lock"
    printf 'makoto-source-model/52 archive-coverage-v266 sha256:%s sha256:%s sha256:%s 23\n' \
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
bind 1ea60e50766fd7ee070705a4485605bb40839986354582d3904876cb24f70975 \
    808a603b53ae3b97b7118e35b1f751fc986683fa23b1c62784c7cdbc95075db0
coverage 264 "$work/ordinary"
cp "$work/missing" "$work/expected"
# The extent rule already proves the two casts. Pin each remaining
# historical gap so a newly opened ID cannot mask a closed one.
cat > "$work/baseline" <<'IDS'
open reader::padded#s0.overflow.1
open reader::padded#s1.overflow.1
open reader::padded#s3.overflow.1
open reader::padded#s4.postcondition.1
open reader::narrow#s3.postcondition.1
open reader::narrow#s6.postcondition.1
open reader::width#s0.overflow.1
open reader::width#s2.overflow.1
open reader::width#s4.overflow.1
open reader::width#s5.postcondition.1
open reader::width#s6.overflow.1
open reader::width#s7.overflow.1
open reader::width#s9.postcondition.1
open reader::amount#s5.postcondition.1
open reader::amount#s8.postcondition.1
IDS
cmp "$work/baseline" "$work/expected"
"$derive" source-model-v52 "$pkg" "$pin" > "$work/report"
grep -q '^total 23 .* open 0$' "$work/report"
"$derive" source-model-candidate-v52 "$pkg" "$work/lock" > "$work/candidate"
cmp "$pin" "$work/candidate"
"$derive" issue-model-selections-v52 "$pkg" "$pin" > "$wire"
test "$(wc -l < "$wire")" -eq 23
awk -F '"' '/"method":111[0-5]}$/ {print "open", $12}' "$wire" | cmp - "$work/expected"
check=source-model-selections-v52
"$derive" "$check" "$pkg" "$pin" "$wire" > "$work/verified"
sed 's@model/52 archive-coverage-v266@model/51 archive-coverage-v264@' "$pin" > "$work/old"
refuse 1 source-model-selections-v51 "$pkg" "$work/old" "$wire"
# Test both reconstructions of the narrowing proof. Method 1033 is
# issued first. Substituting method 1111 must replay the same two goals.
cat > "$work/narrow" <<'IDS'
reader::narrow#s4.overflow.1
reader::amount#s6.overflow.1
IDS
awk -F '"' '/"method":1033}$/ {print $12}' "$wire" | cmp - "$work/narrow"
cat "$work/baseline" > "$work/scale-goals"
sed "s/^/open /" "$work/narrow" >> "$work/scale-goals"
sed 's/"method":1033}/"method":1111}/g' "$wire" > "$work/scale"
awk -F '"' '/"method":1111}$/ {print $12}' "$work/scale" | cmp - "$work/narrow"
"$derive" "$check" "$pkg" "$pin" "$work/scale" > "$work/verified-scale"
for tag in 1033 1110 1111 1112 1113 1114 1115; do
    source=$wire
    if [ "$tag" = 1111 ]; then source=$work/scale; fi
    sed "s/\"method\":$tag}/\"method\":$((tag+1))}/" "$source" > "$work/changed"
    cmp -s "$source" "$work/changed" && exit 1
    refuse 1 "$check" "$pkg" "$pin" "$work/changed" --build
done

# Independently change an operand, assumption, capture, declaration
# or selector. Rehash the modified archive before asking for replay.
for edit in 's/((0 : Int) ≤ x0_n)/((1 : Int) ≤ x0_n)/g' \
    's/((0 : Int) ≤ x0_w)/((-1 : Int) ≤ x0_w)/g' \
    's/(x0_w + (4 : Int))/(x0_w - (4 : Int))/g' \
    's/t0_0 \/ (5 : Int)/t0_0 \/ (0 : Int)/g' \
    's/t1_0 \* (8 : Int)/t1_0 * (18446744073709551615 : Int)/g' \
    's/(decide (x0_w > /(decide (x0_w < /g' \
    's/(decide (x0_w > (18446744073709551615/(decide (x0_w > (18446744073709551616/g' \
    's/t0_0 = true/t0_0 = false/g' 's/t1_0 = false/t1_0 = true/g' \
    's/b0_m = (MakotoPkg/b0_m = (WrongPkg/g' \
    's/(some t3_0)/(some x0_n)/g' 's/b0_n = x0_w/b0_n = (0 : Int)/g' \
    's/if x0_pad = true then/if x0_pad = false then/' \
    's/\.sf_blocks x0_n)/.sf_digits x0_n)/' \
    's/\* x0_n) + (4 : Int)/* x0_n) + (3 : Int)/' \
    's/x0_n + (4 : Int)/x0_n + (5 : Int)/'; do
    sed "$edit" "$work/ordinary" > "$work/altered"
    cmp -s "$work/ordinary" "$work/altered" && exit 1
    coverage 266 "$work/altered"
    grep -Fxf "$work/scale-goals" "$work/missing" > /dev/null
done
for action in build build-checked; do
    "$derive" "$check" "$pkg" "$pin" "$wire" "--$action" > "$work/proved.c"
    "$driver" "$action-locked" "$pkg" "$work/lock" > "$work/locked.c"
    cmp "$work/locked.c" "$work/proved.c"
    "${CC:-cc}" -std=c11 -Werror=return-type -Werror=incompatible-pointer-types -DMAKOTO_TEST "$work/proved.c" -o "$work/test"
    "$work/test"
done
sed 's/(8 \* w + 4)/(8 * w + 3)/' "$pkg/src/reader.mkt" > "$work/changed"
cp "$work/changed" "$pkg/src/reader.mkt"
refuse 1 "$check" "$pkg" "$pin" "$wire" --build-checked
bind e486f0be8de85bfef52e268ed04f8ee3df4afff72b53942669090107630b47ba \
    ca549c3cd51d0a9676de902b0b9b6d18c57197e90281877dde3fb8f97dc0f43e
rc=0
"$derive" source-model-v52 "$pkg" "$pin" > "$work/report" || rc=$?
test "$rc" = 3
grep -Fxq 'open reader::width#s9.postcondition.1' "$work/report"
grep -q '^total 23 .* open 1$' "$work/report"
refuse 3 source-model-candidate-v52 "$pkg" "$work/lock"
refuse 1 issue-model-selections-v52 "$pkg" "$pin"
echo 'Replayed wide arithmetic, both narrowing paths and conditional definitions. The incorrect rounding stayed open.'
