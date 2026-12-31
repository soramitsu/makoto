#!/bin/sh
# Check the word result profile against independently exported statements.
set -eu
export LC_ALL=C
derive=$1
driver=$2
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
pins=$here/source-pinned
pkg=$pins/getrandom
pin=$pins/getrandom.pin
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-word-model.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
wire=$work/proof
check=source-model-selections-v4
issue=issue-model-selections-v4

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

"$driver" lock "$pkg" > "$work/lock"
"$derive" source-model-candidate-v4 "$pkg" "$work/lock" > "$work/candidate"
cmp "$pin" "$work/candidate"
"$derive" source-model-v4 "$pkg" "$pin" > "$work/coverage"
grep -q ' word_outcomes 26 open 0$' "$work/coverage"
grep -Fxq '100 source model obligations verified, including 0 checked weakenings.' "$work/coverage"
"$derive" "$issue" "$pkg" "$pin" > "$wire"
test "$(wc -l < "$wire")" -eq 100
test "$(grep -c '"profile":"makoto-model-selection/4","method":310}$' "$wire")" -eq 26
"$derive" "$check" "$pkg" "$pin" "$wire" > "$work/replay"
grep -Fxq '100 declared library source proofs independently replayed.' "$work/replay"

# Preserve the v166 frontier. Profile v168 adds one method to v166.
refuse 1 issue-model-selections-v3 "$pkg" "$pin"
refuse 1 source-model-selections-v3 "$pkg" "$pin" "$wire"
sed 's@model/4 archive-coverage-v168@model/3 archive-coverage-v166@' "$pin" > "$work/old"
refuse 1 source-model-v3 "$pkg" "$work/old"
refuse 1 "$check" "$pkg" "$work/old" "$wire"
for edit in 's/v168/v167/' 's@model/4@model/04@' 's/ 100$/ 99/'; do
    sed "$edit" "$pin" > "$work/bad"
    refuse 1 "$issue" "$pkg" "$work/bad"
done
for edit in '1d' '1p' '1s@selection/4@selection/3@' '1s/"ordinary":"sha256:/&f/' \
    '1s/"goal":"sha256:/&f/' 's/"method":310}/"method":0310}/' 's/"method":310}/"method":210}/'; do
    sed "$edit" "$wire" > "$work/bad"
    refuse 1 "$check" "$pkg" "$pin" "$work/bad" --build
done

# Alter one low bit of the expected word and rebind both identities
# of all three affected goals, including the later branch hypotheses.
cp -R "$pkg" "$work/changed"
impl=src/getrandom.mkt
sed 's/0x8abcad00u32/0x8abcad01u32/' "$pkg/$impl" > "$work/changed/$impl"
badpin=$pins/getrandom_false.pin
"$driver" lock "$work/changed" > "$work/changed.lock"
refuse 3 source-model-candidate-v4 "$work/changed" "$work/changed.lock"
refuse 3 source-model-v4 "$work/changed" "$badpin" --build
grep -Fxq 'open getrandom::words_preserve_high_bits_and_little_endian_order#s7.assert.1' "$work/err"
refuse 1 "$issue" "$work/changed" "$badpin"
sed -e 's/29e224a0ab2c3a3cd45e32e69d749dd6569759df1d373901908ff99b065c42ed/e52cebec982a35213442deaccb31fedb88d4d673b1e1a416079bbf93c35d8b4b/g' \
     -e 's/534838e2da0205413f0e6864b8f4ed5c0c568691ce021e119adf85de2661b1f7/3f52e9d603f699b674834e9cec3d4874a2e7bbf5e80c4bdd3b97434591de6738/g' \
     -e 's/dde75a46f4e35fe3719ce35ee599f1e3259b98f5db84ebae0ae9112f3a5864a6/6bdae12285a0a9f6151648075386401592281631c1b107d621aa8df27c2dd2b9/g' \
     -e 's/0cd6cd25a066d0a7743677b1e1bfdb60f33131837d1f561d31bbcf9782726ee7/ac89126e1fa5aa57668018cef0df5ba748b1691fb400340b4a157107426dea0e/g' \
    "$wire" > "$work/rebound"
test "$(grep -c 'e52cebec982a3521' "$work/rebound")" -eq 100
grep -q '"goal":"sha256:3f52e9d603f699b6.*"ordinary":"sha256:3f52e9d603f699b6' "$work/rebound"
grep -q '"goal":"sha256:6bdae12285a0a9f6.*"ordinary":"sha256:6bdae12285a0a9f6' "$work/rebound"
grep -q '"goal":"sha256:ac89126e1fa5aa57.*"ordinary":"sha256:ac89126e1fa5aa57' "$work/rebound"
refuse 1 "$check" "$work/changed" "$badpin" "$work/rebound" --build-checked

# Recompute each source lock to test unsupported host operations.
for edit in 's/os_random(\&mut out/os_random(\&out/' 's/os_random(/ffi::os_random(/' \
    's/os_random(\&mut out, n)/os_random(\&mut out, 1)/' 's/os_random(/os_open(/' \
    's/let n = out.len();/let n = 2u64;/'; do
    sed "$edit" "$pkg/$impl" > "$work/changed/$impl"
    "$driver" lock "$work/changed" > "$work/changed.lock"
    refuse 1 source-model-candidate-v4 "$work/changed" "$work/changed.lock"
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
echo 'Checked 100 word result source claims, 26 independent word proofs and a fully rebound false assertion.'
