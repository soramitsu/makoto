#!/bin/sh
# S0 archives for a failed operation on one field of a record.
set -eu
if [ "$#" != 2 ]; then echo "usage: $0 DERIVE DRIVER" >&2; exit 2; fi
export LC_ALL=C
derive=$1
driver=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-field-rollback.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
pkg=$work/restored
mkdir -p "$pkg/src"
cat > "$pkg/Kamotsu.toml" <<'SOURCE'
[package]
name = "restored"
version = "0.1.0"
edition = "2027"

[toolchain]
makoto = "0.2.0"
proof_profile = "makoto-linear/4"

[library]
modules = ["restored"]

[verification]
memory_safety = "required"
arithmetic_safety = "required"
functional_correctness = "required"
concurrency_safety = "required"
verified_dependencies = true
verified_codegen = false
allow_unproven_assumptions = false
SOURCE
cat > "$pkg/src/restored.spec.mkt" <<'SOURCE'
#[derive(Copy)]
pub struct Cell { pub value: u64, }

#[derive(Copy)]
pub struct Pair { pub left: Cell, pub right: Cell, }

pub fn write(cell: &mut Cell, enabled: bool) -> bool
    ensures !result ==> cell == old(cell);

pub fn write_left(pair: &mut Pair, enabled: bool) -> bool
    ensures !result ==> pair == old(pair);
SOURCE
cat > "$pkg/src/restored.mkt" <<'SOURCE'
pub fn write(cell: &mut Cell, enabled: bool) -> bool {
    if !enabled { return false; }
    cell.value = 42;
    true
}

pub fn write_left(pair: &mut Pair, enabled: bool) -> bool {
    let ok = write(&mut pair.left, enabled);
    ok
}
SOURCE
pin=$work/pin
wire=$work/receipt
check_archives() {
    "$driver" lock "$pkg" > "$work/lock"
    printf 'makoto-seed/1 sha256:%s\n' "$1" | cmp - "$work/lock"
    printf 'makoto-source-model/69 archive-coverage-v300 sha256:%s sha256:%s sha256:%s %s\n' \
        "$1" "$2" "$2" "$3" > "$pin"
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
check_archives e0b87c46f6a9e12bfde349d801f5bdf775fbb6f1d7babf52fb4226fc1509b43e \
    1e8e3e1fa8f31ce8039011523cce2365c5f0304a8959013a61a03a67478bf4b2 3
sed 's@model/69 archive-coverage-v300@model/68 archive-coverage-v298@' "$pin" > "$work/old"
rc=0
"$derive" source-model-v68 "$pkg" "$work/old" > "$work/report" || rc=$?
test "$rc" = 3
grep -Fxq 'open restored::write_left#s2.postcondition.1' "$work/report"
grep -q '^total 3 .* open 1$' "$work/report"
refuse 1 issue-model-selections-v68 "$pkg" "$work/old"
"$derive" source-model-v69 "$pkg" "$pin" > "$work/report"
grep -q '^total 3 .* rollback_projection 1 .*open 0$' "$work/report"
"$derive" source-model-candidate-v69 "$pkg" "$work/lock" > "$work/candidate"
cmp "$pin" "$work/candidate"
"$derive" issue-model-selections-v69 "$pkg" "$pin" > "$wire"
test "$(wc -l < "$wire")" -eq 3
grep -F '"id":"restored::write_left#s2.postcondition.1",' "$wire" | grep -Fq '"profile":"makoto-model-selection/69","method":1212}'
check=source-model-selections-v69
for action in build build-checked; do
    "$derive" "$check" "$pkg" "$pin" "$wire" "--$action" > "$work/proved.c"
    "$driver" "$action-locked" "$pkg" "$work/lock" > "$work/locked.c"
    cmp "$work/locked.c" "$work/proved.c"
    "${CC:-cc}" -std=c11 -Werror=return-type -Werror=incompatible-pointer-types -DMAKOTO_TEST "$work/proved.c" -o "$work/test"
    "$work/test"
done
for edit in 's/"method":1212}/"method":1211}/' 's/"method":1212}/"method":1012}/' 's/"method":1212}/"method":1213}/' '3d' '3p'; do
    sed "$edit" "$wire" > "$work/changed"
    ! cmp -s "$wire" "$work/changed" || exit 1
    refuse 1 "$check" "$pkg" "$pin" "$work/changed" --build-checked
done

# No earlier profile may use method 1212.
version=0
for coverage in 153 154 166 168 170 172 174 176 178 182 184 186 188 190 192 194 196 198 200 202 204 206 208 210 212 214 216 218 220 222 224 226 228 230 232 234 236 238 240 242 244 246 248 250 252 254 256 258 260 262 264 266 268 270 272 274 276 278 280 282 284 286 288 290 292 294 296 298; do
    version=$((version + 1))
    sed "s@model/69 archive-coverage-v300@model/$version archive-coverage-v$coverage@" "$pin" > "$work/old"
    sed "s@model-selection/69@model-selection/$version@g" "$wire" > "$work/changed"
    refuse 1 "source-model-selections-v$version" "$pkg" "$work/old" "$work/changed" --build
done
test "$version" = 68

# A successful call may overwrite an old value different from 42.
spec=$pkg/src/restored.spec.mkt
cp "$spec" "$work/original"
sed 's/!result ==> pair/result ==> pair/' "$work/original" > "$spec"
refuse 1 "$check" "$pkg" "$pin" "$wire" --build
check_archives d2f028c85e5abd437bd50b042182ff79b1f0cb840e2365f9e6696a9ff82d43cc \
    765acbc61a4f52f153d3d95952d67fdf23c01481bdc925a31a2c16a657ac63e7 3
rc=0
"$derive" source-model-v69 "$pkg" "$pin" > "$work/report" || rc=$?
test "$rc" = 3
grep -Fxq 'open restored::write_left#s2.postcondition.1' "$work/report"
grep -q '^total 3 .* rollback_projection 0 .*open 1$' "$work/report"
refuse 3 source-model-candidate-v69 "$pkg" "$work/lock"
refuse 1 issue-model-selections-v69 "$pkg" "$pin"
refuse 1 "$check" "$pkg" "$pin" "$wire" --build-checked
echo 'Verified failed field updates preserve the enclosing record and rejected a reversed guard.'
