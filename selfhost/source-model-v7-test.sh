#!/bin/sh
# Check the slice view profile against independently exported statements.
set -eu
export LC_ALL=C
derive=$1
driver=$2
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
pins=$here/source-pinned
pkg=$pins/language_tags
pin=$pins/language_tags.pin
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-slice-model.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
wire=$work/proof
check=source-model-selections-v7
issue=issue-model-selections-v7

refuse() {
    need=$1
    shift
    rc=0
    "$derive" "$@" > "$work/out" 2> "$work/err" || rc=$?
    if [ "$rc" != "$need" ] || [ -s "$work/out" ]; then
        cat "$work/err" >&2
        echo "Expected status $need and empty output from $*" >&2
        exit 1
    fi
}

"$driver" verify-tree "$pkg" 7b796f110e4460d466dcd37b32a7e5343ebc5cdb9b95a005f4269a6c9fa87a9a > /dev/null
"$driver" lock "$pkg" > "$work/lock"
"$derive" source-model-candidate-v7 "$pkg" "$work/lock" > "$work/candidate"
cmp "$pin" "$work/candidate"
"$derive" source-model-v7 "$pkg" "$pin" > "$work/coverage"
grep -q '^total 399 established 227 supplemental 80 projection 84 concrete 8 .* open 0$' "$work/coverage"
grep -Fxq '399 source model obligations verified, including 0 checked weakenings.' "$work/coverage"
"$derive" "$issue" "$pkg" "$pin" > "$wire"
test "$(wc -l < "$wire")" -eq 399
test "$(grep -c '"profile":"makoto-model-selection/7","method":[1-9][0-9]*}$' "$wire")" -eq 399
"$derive" "$check" "$pkg" "$pin" "$wire" > "$work/replay"
grep -Fxq '399 declared library source proofs independently replayed.' "$work/replay"

# Preserve the v172 frontier. The mandatory source pin also fixes the renderer version.
refuse 1 issue-model-selections-v6 "$pkg" "$pin"
refuse 1 source-model-selections-v6 "$pkg" "$pin" "$wire"
sed 's@model/7 archive-coverage-v174@model/6 archive-coverage-v172@' "$pin" > "$work/old"
refuse 1 source-model-v6 "$pkg" "$work/old"
refuse 1 "$check" "$pkg" "$work/old" "$wire"
for edit in 's/v174/v171/' 's@model/7@model/07@' 's/ 399$/ 398/'; do
    sed "$edit" "$pin" > "$work/bad"
    refuse 1 "$issue" "$pkg" "$work/bad"
done
for edit in '1d' '1p' '1s@selection/7@selection/6@' '1s/"ordinary":"sha256:/&f/' \
    '1s/"goal":"sha256:/&f/' '1s/"method":[0-9]*}/"method":0311}/' '1s/"method":[0-9]*}/"method":0}/'; do
    sed "$edit" "$wire" > "$work/bad"
    refuse 1 "$check" "$pkg" "$pin" "$work/bad" --build
done

# Change the successful case-insensitive comparison and regenerate its
# source pin. Rebind both goal fields and the pin hash on the old wire.
cp -R "$pkg" "$work/changed"
spec=src/language_tags.spec.mkt
body=src/language_tags.mkt
sed 's/0, 2, \[101, 110\]) == true;/0, 2, [101, 110]) == false;/' "$pkg/$spec" > "$work/changed/$spec"
badpin=$pins/language_tags_false.pin
"$driver" lock "$work/changed" > "$work/changed.lock"
refuse 3 source-model-candidate-v7 "$work/changed" "$work/changed.lock"
refuse 3 source-model-v7 "$work/changed" "$badpin" --build
grep -Fxq 'open language_tags::@example12#d.example.2' "$work/err"
refuse 1 "$issue" "$work/changed" "$badpin"
sed -e 's/ae715bd8bdf4b19db3f75a31edd2a207654ea2d2eb431a24a59747cecf07f5ce/fb1ce57f6a0d45393bf27a3ceceaad18b8d81e63c15f536b16b842a2537c6543/g' \
    -e 's/252e6d5763ab462ff5ab9ea19819510d12704037d5ac5359fcdaacba82476df8/6296e12e2c474b5acfe3cf19777b4bce29e79d30361dc0b7c5feb703e34a218a/g' \
    "$wire" > "$work/rebound"
test "$(grep -c 'fb1ce57f6a0d4539' "$work/rebound")" -eq 399
grep -q '"goal":"sha256:6296e12e2c474b5a.*"ordinary":"sha256:6296e12e2c474b5a' "$work/rebound"
refuse 1 "$check" "$work/changed" "$badpin" "$work/rebound" --build-checked

# Preserve the signed result and the original postcondition.
cp "$pkg/$spec" "$work/changed/$spec"
sed 's/return (n - 1) as i32;/return -1;/' "$pkg/$body" > "$work/changed/$body"
"$driver" lock "$work/changed" > "$work/changed.lock"
refuse 3 source-model-candidate-v7 "$work/changed" "$work/changed.lock"
cp "$pkg/$body" "$work/changed/$body"

# A label may coincide with a caller local. A field value may not capture
# a caller local. The view operator also requires a supported slice.
for edit in '/^pub const NO_TAG/s/primary_end: 0/primary_end: primary_end/' \
    's/lit@);/start@);/'; do
    sed "$edit" "$pkg/$spec" > "$work/changed/$spec"
    "$driver" lock "$work/changed" > "$work/changed.lock"
    refuse 1 source-model-candidate-v7 "$work/changed" "$work/changed.lock"
done

if [ "${3:-}" = full ]; then
    for mode in build build-checked; do
        "$derive" "$check" "$pkg" "$pin" "$wire" "--$mode" > "$work/proved.c"
        "$driver" "$mode-locked" "$pkg" "$work/lock" > "$work/locked.c"
        cmp "$work/proved.c" "$work/locked.c"
        cc -std=c11 -Werror=return-type -Werror=incompatible-pointer-types -DMAKOTO_TEST "$work/proved.c" -o "$work/suite"
        (cd "$work" && ./suite)
    done
fi
echo 'Checked 399 language tag claims, malformed proofs and a fully rebound false example.'
