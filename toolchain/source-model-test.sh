#!/bin/sh
# The large package is optional. The ordinary smoke fixture exercises a
# symbolic callee, a concrete model projection, both literal polarities
# and a fully repinned erroneous test.
set -eu
export LC_ALL=C
derive=$1
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
pins=$here/source-pinned
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
run_check() {
    expected=$1
    shift
    code=0
    "$derive" source-model-v1 "$@" >"$tmp/out" 2>"$tmp/err" || code=$?
    if [ "$code" != "$expected" ]; then
        cat "$tmp/out" "$tmp/err" >&2
        echo "Unexpected source model status $code for $*" >&2
        exit 1
    fi
    if [ "$code" = 1 ] || [ "$code" = 2 ]; then test ! -s "$tmp/out"; fi
    if [ "$code" != 0 ] && [ "$#" -ge 2 ]; then
        for action in --build --build-checked; do
            status=0
            "$derive" source-model-v1 "$@" "$action" >"$tmp/rejected.c" 2>"$tmp/refusal" || status=$?
            test "$status" = "$code"
            test ! -s "$tmp/rejected.c"
            if [ "$code" = 3 ]; then
                grep '^open ' "$tmp/out" > "$tmp/open"
                grep '^open ' "$tmp/refusal" > "$tmp/unresolved"
                cmp "$tmp/open" "$tmp/unresolved"
            fi
        done
    fi
}
pkg=$tmp/sample
cp -Rp "$pins/model_sample" "$pkg"
pin=$pins/model_sample.pin
run_check 0 "$pkg" "$pin"
grep -Fxq '11 source model obligations verified, including 2 checked weakenings.' "$tmp/out"
run_check 2 "$pkg"
run_check 2 "$pkg" "$pin" extra
source_id=a29da918b1ef166349606d3dcf5e7afc8e39391498413cf3c85b2a6e34128e73
plain=f351f02a723ad89016a1aa4f39ffc4e7866545d63d58d5842e10d94528bef7ae
expanded=08813d5a2e6f22e853bc15777f1f9774b2680cb9969cd5c2a9c6f8d191400a61
for change in "s/$source_id/$plain/" "s/$plain/$expanded/" "s/$expanded/$plain/" \
    's@model/1@model/01@' 's@model/1@archive/3@' 's/v153/v152/' 's/v153/v0153/' \
    's/ 11$/ 12/' 's/ 11$/ 011/' 's/ 11$/ 0/' 's/ 11$/ 18446744073709551616/' 's/ 11$/ 11 extra/'; do
    sed "$change" "$pin" >"$tmp/bad"
    run_check 1 "$pkg" "$tmp/bad"
done
tr -d '\n' <"$pin" >"$tmp/bad"
run_check 1 "$pkg" "$tmp/bad"
printf '\n\n' >>"$tmp/bad"
run_check 1 "$pkg" "$tmp/bad"

# The root language is checked even if the manifest hash is replaced.
sed 's/makoto = "0.2.0"/makoto = "0.1.0"/' "$pins/model_sample/Kamotsu.toml" >"$pkg/Kamotsu.toml"
sed "s/$source_id/299711ca24b9d25cbbeff6fee08cc93215daf2c72540b8a2ccce25cdf0a99712/" "$pin" >"$tmp/bad"
run_check 1 "$pkg" "$tmp/bad"
cp "$pins/model_sample/Kamotsu.toml" "$pkg/"
spec=src/model_sample.spec.mkt
sed 's/contract_model/contract_cases/' "$pins/model_sample/$spec" >"$pkg/$spec"
sed "s/$source_id/7751a9ac593353060147a8aa8b6595562c607e01a0e5f33096156a8f70914335/" "$pin" >"$tmp/bad"
run_check 1 "$pkg" "$tmp/bad"
cp "$pins/model_sample/$spec" "$pkg/$spec"

# Preserve the model declaration. Change only the comparison value in
# the original test. A new, fully matching pin must reach proof failure.
impl=src/model_sample.mkt
sed 's/let want = \[1u8, 2\];/let want = [1u8, 3];/' "$pins/model_sample/$impl" >"$pkg/$impl"
run_check 1 "$pkg" "$pin"
run_check 3 "$pkg" "$pins/model_false.pin"
grep -Fxq 'open model_sample::projected#s3.assert.1' "$tmp/out"
# A branching helper's local has the same source name as the caller's
# local. A change to its contract leaves the model body intact. Even if
# that body would suffice, the ordinary caller must still be proved.
branch=$pins/model_branches
run_check 0 "$branch" "$pins/model_branches.pin"
grep -Fq '11 source model obligations verified' "$tmp/out"
cp -Rp "$branch" "$tmp/opaque"
sed -e 's/^pub fn keep(x: u8) -> u8 ensures result == x;/pub fn keep(x: u8) -> u8 ensures result == result;/' \
    -e '/^example keep(3) != 2;/d' "$branch/src/branches.spec.mkt" >"$tmp/opaque/src/branches.spec.mkt"
run_check 3 "$tmp/opaque" "$pins/model_opaque.pin"
grep -Fxq 'open branches::copied#s2.postcondition.1' "$tmp/out"
echo 'Verified model source, both archive identities and rejection of the repinned false assertion.'
if [ "$#" = 2 ] && [ "$2" = full ]; then
    run_check 0 "$pins/model-closure/norito" "$pins/norito-modern.pin"
    grep -Fxq '2852 source model obligations verified, including 12 checked weakenings.' "$tmp/out"
    tail -n 1 "$tmp/out"
elif [ "$#" != 1 ]; then
    exit 2
fi
