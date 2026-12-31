#!/bin/sh
# End-to-end replay of the UUID source model. When called by the kit
# test, use the exact proof that was just verified in both build modes.
set -eu
export LC_ALL=C
d=$1
driver=$2
root=$3/libraries/uuid
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
pin=$here/source-pinned/uuid-v39.pin
previous=$here/source-pinned/uuid-v37.open
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-assembly.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
"$driver" lock "$root" > "$work/lock"
cmp "$work/lock" "$3/locks/uuid"
check=source-model-selections-v39
if [ "$#" -eq 3 ]; then
    wire=$work/proof
    "$d" issue-model-selections-v39 "$root" "$pin" > "$wire"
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
# the complete list against the independent S0 UUID release.
test "$(wc -l < "$wire")" -eq 654
test "$(grep -c '"profile":"makoto-model-selection/39","method":[1-9][0-9]*}$' "$wire")" -eq 654
awk -F '"' '$8 != $16 {exit 1} {print $12, $8}' "$wire" > "$work/ordered"
test "$(shasum -a 256 < "$work/ordered" | cut -c1-64)" = f62223dde9c4939045b6de1759959d246baa6bf564948a8bf241dd9bce72b79a
awk -F '"' '/"method":94[0-8]}$/ {print "open", $12}' "$wire" > "$work/new"
cmp "$work/new" "$previous"
sed -n 's/.*"method":\(94[0-8]\)}$/\1/p' "$wire" > "$work/witnesses"
printf '%s\n' 941 941 942 942 944 946 948 947 945 940 943 943 943 943 | cmp - "$work/witnesses"

refuse() {
    status=0
    "$d" "$@" > "$work/refused" 2> "$work/err" || status=$?
    test "$status" = 1
    test ! -s "$work/refused"
}
refuse source-model-selections-v38 "$root" "$pin" "$wire"
sed '1s/"method":/"method":0/' "$wire" > "$work/bad"
refuse "$check" "$root" "$pin" "$work/bad" --build-checked
sed 's/"method":941}/"method":942}/' "$wire" > "$work/bad"
refuse "$check" "$root" "$pin" "$work/bad" --build

# Keep all definitions and the full statements for the fourteen previously
# open obligations. These diagnostic subsets have no build authority.
"$d" export-model-v1 "$root" "$pin" --ordinary > "$work/archive"
test "sha256:$(shasum -a 256 < "$work/archive" | cut -c1-64)" = "$(cut -d' ' -f4 "$pin")"
tr '\000\n' '\n\037' < "$work/archive" > "$work/rows"
tr '\n\037' '\000\n' < "$work/rows" | cmp - "$work/archive"
awk 'NR == FNR {want[$2] = 1; next}
     FNR == 1 {print; next}
     FNR % 2 == 0 {keep = ($0 in want)}
     keep {print}' "$previous" "$work/rows" > "$work/subset"
test "$(wc -l < "$work/subset")" -eq 29
coverage() {
    tr '\n\037' '\000\n' < "$1" > "$work/bytes"
    digest=$(shasum -a 256 < "$work/bytes" | cut -c1-64)
    status=0
    "$d" "archive-coverage-v$2" "$work/bytes" "$digest" > "$work/report" || status=$?
    test "$status" = "$3"
    grep -q "^total $4 .* open $5$" "$work/report"
}
coverage "$work/subset" 238 3 14 14
grep '^open ' "$work/report" | cmp - "$previous"
coverage "$work/subset" 240 0 14 0
for item in 'projected_sums 1' 'indexed_sums 2' 'literal_sums 2' 'finite_outcomes 4' \
    'guarded_policies 1' 'branch_equivalences 1' 'selected_constants 1' \
    'selected_arguments 1' 'nested_selections 1'; do
    grep -q " $item " "$work/report"
done

# Negation of every newly closed proposition must stay open. The
# example checks have no outer premises or leading indentation.
awk -F '\037' 'BEGIN {OFS=FS} NR > 1 && NR % 2 == 1 {
    if (substr($NF,1,2)=="  ") $NF="  ¬(" substr($NF,3) ")"
    else $NF="¬(" $NF ")"
} {print}' "$work/subset" > "$work/negated"
coverage "$work/negated" 240 3 14 14
grep '^open ' "$work/report" | cmp - "$previous"

# Drop an essential equality from each of the ten non-example claims
# and change the declared predicates for the four closed examples.
awk -F '\037' 'BEGIN {OFS=FS; split("23 75 6 20 35 23 78 24 47 21", missing, " ")}
    NR == 1 {
        found = 0
        for (i=1; i<NF; i++) {
            if (index($i, "def m_uuid.sf_accepted ")==1) {
                found += sub(/→ False/, "→ True", $(i+1))
            }
            if (index($i, "def m_uuid.sf_simple_text ")==1)
                found += sub(/ = \(32 : Int\)/, " = (31 : Int)", $(i+1))
            if (index($i, "def m_uuid.sf_canonical ")==1)
                found += sub(/ = \(36 : Int\)/, " = (35 : Int)", $(i+1))
        }
        if (found!=3) exit 1
    }
    NR > 1 && NR <= 21 && NR % 2 == 1 {
        row=missing[(NR-1)/2]
        if (index($(row+1), "  (h" row " : ") != 1) exit 1
        $(row+1)="  (h" row " : (0 : Int) = (0 : Int)) →"
    }
    {print}' "$work/subset" > "$work/weaker"
coverage "$work/weaker" 240 3 14 14
grep '^open ' "$work/report" | cmp - "$previous"

# Rebind every changed identity for the false postcondition, including
# the specification checks and examples that refer to it.
badroot=$work/altered
cp -R "$root" "$badroot"
sed 's/result\.hi as int == be_hi/result.hi as int != be_hi/' "$root/src/uuid.spec.mkt" > "$badroot/src/uuid.spec.mkt"
badpin=$here/source-pinned/uuid-altered-v39.pin
"$driver" lock "$badroot" > "$work/altered.lock"
test "$(cut -d' ' -f2 "$work/altered.lock")" = "$(cut -d' ' -f3 "$badpin")"
sed \
    -e 's/sha256:ca598c6c96eb4ade0dc8ee6b427f921edbec83ddc092a786d8bf0efde31210e5/sha256:4535a012b615196e1f2d99c28b0a654a50d0eec159979e2f586138a3718b5811/g' \
    -e '203s/sha256:2727e268d3a3d5732bcd3fad27263347447d3f0c19f728a3e059f38ea905a4ce/sha256:6ff2f288e9d58b3a36a183ad66cdb196117687ac118360bb43a4a2fa42aa8235/g' \
    -e '636s/sha256:9e9fc01b657a6ee52d097995818e921baeb47f2706440803fc867f88d1c05fa7/sha256:5471e8834fa24e7d4c526466cd36bd839a4f7d5b2437034b140643a3b7d5b442/g' \
    -e '638s/sha256:aff1d637e94eed6c11e7d028aa406aac62ba095ec48c7e312d4256b239b88a1c/sha256:f8bae0996c9d145e7d389bd65f4beb2c1596251abaf5b211206879084714ac98/g' \
    "$wire" > "$work/rebound"
test "$(grep -c '4535a012b615196e1f2d99c28b0a654a50d0eec159979e2f586138a3718b5811' "$work/rebound")" -eq 654
awk -F '"' '$8 != $16 {exit 1} {print $12, $8}' "$work/rebound" > "$work/altered-ids"
test "$(shasum -a 256 < "$work/altered-ids" | cut -c1-64)" = 340bb905a034e92ed2f53c05b7850125489f7297b943dca5f8dbe95ae4e43327
"$d" export-model-v1 "$badroot" "$badpin" --ordinary > "$work/altered-archive"
test "sha256:$(shasum -a 256 < "$work/altered-archive" | cut -c1-64)" = "$(cut -d' ' -f4 "$badpin")"
refuse "$check" "$badroot" "$badpin" "$work/rebound" --build-checked
echo 'Verified 654 UUID statements and rejected negated claims, weakened premises, changed predicates, a false source postcondition and invalid selections.'
