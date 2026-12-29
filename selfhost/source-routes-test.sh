#!/bin/sh
# End-to-end replay of the URL source model. When called by the kit
# test, use the exact proof that was just verified in both build modes.
set -eu
export LC_ALL=C
d=$1
driver=$2
root=$3/libraries/url
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
pin=$here/source-pinned/url-v35.pin
previous=$here/source-pinned/url-v33.open
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-routes.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
"$driver" lock "$root" > "$work/lock"
cmp "$work/lock" "$3/locks/url"
check=source-model-selections-v35
if [ "$#" -eq 3 ]; then
    wire=$work/proof
    "$d" issue-model-selections-v35 "$root" "$pin" > "$wire"
    for action in build build-checked; do
        "$d" "$check" "$root" "$pin" "$wire" "--$action" > "$work/verified.c"
        "$driver" "$action-locked" "$root" "$work/lock" > "$work/locked.c"
        cmp "$work/verified.c" "$work/locked.c"
        "${CC:-cc}" -std=c11 -Werror=return-type -Werror=incompatible-pointer-types -DMAKOTO_TEST "$work/verified.c" -o "$work/test"
        "$work/test"
    done
else
    wire=$4
fi

# All ordinary and published goals have the same identities. Compare
# the complete list against the independent S0 URL release.
test "$(wc -l < "$wire")" -eq 1212
test "$(grep -c '"profile":"makoto-model-selection/35","method":[1-9][0-9]*}$' "$wire")" -eq 1212
awk -F '"' '$8 != $16 {exit 1} {print $12, $8}' "$wire" > "$work/ordered"
test "$(shasum -a 256 < "$work/ordered" | cut -c1-64)" = 861060a78e0dc66fa03a6a1497a2621164fa29e13b64f0509818cba723fc00ea
awk -F '"' '/"method":86[0-8]}$/ {print "open", $12}' "$wire" > "$work/new"
cmp "$work/new" "$previous"
sed -n 's/.*"method":\(86[0-8]\)}$/\1/p' "$wire" > "$work/witnesses"
printf '%s\n' 863 861 866 864 862 860 867 868 868 865 | cmp - "$work/witnesses"

refuse() {
    status=0
    "$d" "$@" > "$work/refused" 2> "$work/err" || status=$?
    test "$status" = 1
    test ! -s "$work/refused"
}
refuse source-model-selections-v34 "$root" "$pin" "$wire"
sed '1s/"method":/"method":0/' "$wire" > "$work/bad"
refuse "$check" "$root" "$pin" "$work/bad" --build-checked
sed 's/"method":863}/"method":860}/' "$wire" > "$work/bad"
refuse "$check" "$root" "$pin" "$work/bad" --build

# Keep all definitions and the full statements for the ten previously
# open obligations. These diagnostic subsets have no build authority.
"$d" export-model-v1 "$root" "$pin" --ordinary > "$work/archive"
test "sha256:$(shasum -a 256 < "$work/archive" | cut -c1-64)" = "$(cut -d' ' -f4 "$pin")"
tr '\000\n' '\n\037' < "$work/archive" > "$work/rows"
tr '\n\037' '\000\n' < "$work/rows" | cmp - "$work/archive"
awk 'NR == FNR {want[$2] = 1; next}
     FNR == 1 {print; next}
     FNR % 2 == 0 {keep = ($0 in want)}
     keep {print}' "$previous" "$work/rows" > "$work/subset"
test "$(wc -l < "$work/subset")" -eq 21
coverage() {
    tr '\n\037' '\000\n' < "$1" > "$work/bytes"
    digest=$(shasum -a 256 < "$work/bytes" | cut -c1-64)
    status=0
    "$d" "archive-coverage-v$2" "$work/bytes" "$digest" > "$work/report" || status=$?
    test "$status" = "$3"
    grep -q "^total $4 .* open $5$" "$work/report"
}
coverage "$work/subset" 230 3 10 10
grep '^open ' "$work/report" | cmp - "$previous"
coverage "$work/subset" 232 0 10 0
grep -q ' checked_envelopes 2 ' "$work/report"
awk -F '\037' 'BEGIN {OFS=FS} NR > 1 && NR % 2 == 1 {$NF="  ¬(" substr($NF,3) ")"} {print}' "$work/subset" > "$work/negated"
coverage "$work/negated" 232 3 10 10
grep '^open ' "$work/report" | cmp - "$previous"

# The two overflow proofs must derive all eight intermediate bounds
# again. Replace one entire supporting premise by a tautology at a time.
for row in 24 6 25 34 95 127 194 206; do
    awk -F '\037' -v row="$row" 'BEGIN {OFS=FS}
        NR == 1 || NR == 16 || NR == 18 {print}
        NR == 17 || NR == 19 {
            if (index($(row+1), "  (h" row " : ") != 1) exit 1
            $(row+1)="  (h" row " : (0 : Int) = (0 : Int)) →"
            print
        }' "$work/subset" > "$work/weaker"
    coverage "$work/weaker" 232 3 2 2
done

# Rebind every changed identity for the false postcondition, including
# the specification checks and examples that refer to it.
badroot=$work/altered
cp -R "$root" "$badroot"
sed '/^pub fn same_origin(/,/^$/s/a\.path_start == b\.path_start/a.path_start != b.path_start/' "$root/src/url.spec.mkt" > "$badroot/src/url.spec.mkt"
badpin=$here/source-pinned/url-altered-v35.pin
"$driver" lock "$badroot" > "$work/altered.lock"
test "$(cut -d' ' -f2 "$work/altered.lock")" = "$(cut -d' ' -f3 "$badpin")"
sed \
    -e 's/sha256:67bdca2d3203a8a068112bc51426e5548a5fc19d6529581cc047ac1b5159f78c/sha256:7735194f27e71105971092e1390503d0bd75fff7878a65687d135dd3949bde12/g' \
    -e '37s/sha256:c2760fcadc68d75986fe261711bf1d460fd071452d8a4aa37fc05fe1eb1e604d/sha256:1f5d93e2f5638e1e7a4d2e055260ee8ec2987b5bf0f0dd5d4f6de6e6653c83e0/g' \
    -e '38s/sha256:87103260fe991c8d3cfe2a0b888bfbec338fa87a19ad4ad5a9558221939faf0d/sha256:85865d5ddd9b1e6fdfb5077097acda8e6fadc497f6a8bb55877aa26c7d7443a8/g' \
    -e '39s/sha256:7eeaba00900e8b5672c5a052337b62e7a6a1dc535e89bf29bb17aca802e22451/sha256:0a9f893f6653a20e3e957d5d0dcdf4b1c297478f3a7646e8540595b83115b2a0/g' \
    -e '54s/sha256:4f2f4bd5a878b37b01bb03857b7c306f589e7c586929d5ff69711cca372e9d3b/sha256:5ab8eb4db2440a321980dd30d60e0dd148ce8ee98242d6a6a256aad5bcb4a187/g' \
    -e '57s/sha256:fc6d0878afce005bff93f229bd1257d855c3164a4889df040fd600b8a5e13182/sha256:434c9ecdb1d55b82736105fac3069567df98f56e1a9066cc512639afc6787049/g' \
    -e '1164s/sha256:43b74cf40496a27694cd1006797401d2cfd0c29ea2a21d1ccc4dc5a34056a236/sha256:e2fa8b5f27c3fd8f59e6730569eeeee2f08871c989f1ac3738ed6357598a676c/g' \
    -e '1166s/sha256:a422ff49a6d98b700b51bb926c414ffcf60afe8a46e978d8bf6c9b74b56f6c76/sha256:d9dab7b057c133bc563d65de7ad814cb7a25f559b3ba4eba0910d9f82facdff7/g' \
    "$wire" > "$work/rebound"
test "$(grep -c '7735194f27e71105971092e1390503d0bd75fff7878a65687d135dd3949bde12' "$work/rebound")" -eq 1212
awk -F '"' '$8 != $16 {exit 1} {print $12, $8}' "$work/rebound" > "$work/altered-ids"
test "$(shasum -a 256 < "$work/altered-ids" | cut -c1-64)" = 2b633a347558f246eda64a3be62e51e1f5b76fd784d5254fc9233ae9aafd9734
"$d" export-model-v1 "$badroot" "$badpin" --ordinary > "$work/altered-archive"
test "sha256:$(shasum -a 256 < "$work/altered-archive" | cut -c1-64)" = "$(cut -d' ' -f4 "$badpin")"
refuse "$check" "$badroot" "$badpin" "$work/rebound" --build-checked
echo 'Verified 1212 URL statements and rejected negated claims, weakened premises, a false source postcondition and invalid selections.'
