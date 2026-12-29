#!/bin/sh
# Exercise model 25 on linked iroha_version. source-ports-test.sh can
# supply the proof it has just checked in both emission modes.
set -eu
export LC_ALL=C
d=$1
driver=$2
root=$3/libraries/iroha_version
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
pin=$here/source-pinned/iroha_version-v25.pin
expected=$here/source-pinned/iroha_version-v24.open
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-extents.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
"$driver" lock "$root" > "$work/lock"
cmp "$work/lock" "$3/locks/iroha_version"
check=source-model-selections-v25
if [ "$#" -eq 3 ]; then
    wire=$work/proof
    "$d" issue-model-selections-v25 "$root" "$pin" > "$wire"
    for action in build build-checked; do
        "$d" "$check" "$root" "$pin" "$wire" "--$action" > "$work/verified.c"
        "$driver" "$action-locked" "$root" "$work/lock" > "$work/locked.c"
        cmp "$work/verified.c" "$work/locked.c"
        "${CC:-cc}" -std=c11 -Werror=return-type -Werror=incompatible-pointer-types -DMAKOTO_TEST "$work/verified.c" -o "$work/test"
        "$work/test"
    done
else
    wire=$4
    "$d" "$check" "$root" "$pin" "$wire" > "$work/replay"
    grep -Fxq '3170 declared library source proofs independently replayed.' "$work/replay"
fi

# Independent ordered ID and goal digests. Exactly twelve published
# claims receive extra premises. The selected methods prove ordinary claims.
test "$(wc -l < "$wire")" -eq 3170
test "$(grep -c '"profile":"makoto-model-selection/25","method":[1-9][0-9]*}$' "$wire")" -eq 3170
awk -F '"' '{print $12, $8}' "$wire" > "$work/published"
awk -F '"' '{print $12, $16}' "$wire" > "$work/ordinary"
test "$(shasum -a 256 < "$work/published" | cut -c1-64)" = 16d7c9b3e9183ec42aec75c4310141d8e3707e62e5abbb81be2414420c2c8e74
test "$(shasum -a 256 < "$work/ordinary" | cut -c1-64)" = 7e44b63c015af82a6db3026e716e9d9c6039988461586c0716dc99a148dbec5a
test "$(awk -F '"' '$8 != $16 {n++} END {print n}' "$wire")" -eq 12
awk -F '"' '/"method":75[0-6]}$/ {print "open", $12}' "$wire" > "$work/new"
cmp "$work/new" "$expected"
for n in 750 751 752 753 754 755 756; do
    grep -q '"method":'"$n"'}$' "$wire"
done

refuse() {
    status=0
    "$d" "$@" > "$work/refused" 2> "$work/err" || status=$?
    test "$status" = 1
    test ! -s "$work/refused"
}
refuse source-model-selections-v24 "$root" "$pin" "$wire"
sed '1s/"method":/"method":0/' "$wire" > "$work/bad"
refuse "$check" "$root" "$pin" "$work/bad" --build-checked
sed 's/"method":750}/"method":751}/' "$wire" > "$work/bad"
refuse "$check" "$root" "$pin" "$work/bad" --build

# Only for diagnostic mutation tests, extract the seven statements from
# the regenerated ordinary archive. Keep all definitions, premises and IDs.
# Convert record separators to newlines reversibly for text utilities.
"$d" export-model-v1 "$root" "$pin" --ordinary > "$work/archive"
tr '\000\n' '\n\037' < "$work/archive" > "$work/rows"
tr '\n\037' '\000\n' < "$work/rows" | cmp - "$work/archive"
awk 'NR == FNR {want[$2] = 1; next}
     FNR == 1 {print; next}
     FNR % 2 == 0 {keep = ($0 in want)}
     keep {print}' "$expected" "$work/rows" > "$work/subset"
test "$(wc -l < "$work/subset")" -eq 15
tr '\n\037' '\000\n' < "$work/subset" > "$work/true"
coverage() {
    digest=$(shasum -a 256 < "$1" | cut -c1-64)
    status=0
    "$d" "archive-coverage-v$2" "$1" "$digest" > "$work/report" || status=$?
    test "$status" = "$3"
    grep -q "^total ${5:-7} .* open $4$" "$work/report"
}
coverage "$work/true" 210 3 7
grep '^open ' "$work/report" | cmp - "$expected"
coverage "$work/true" 212 0 0
for label in written_headers predicate_results overwritten_tags readback_records complete_writes failed_writes trailing_reads; do
    grep -q " $label 1 " "$work/report"
done

# Alter each consequent once. The last line is the goal, so every premise
# including all reader and writer contracts must stay byte-for-byte intact.
awk 'NR == 1 || NR % 2 == 0 {print; next}
    {
        n = split($0, lines, "\037")
        tail = lines[n]
        changed = 0
        if (NR == 3) changed = sub(/= x0_error.f_version/, "≠ x0_error.f_version", tail)
        if (NR == 5) changed = sub(/f_version := \(2 : Int\)/, "f_version := (3 : Int)", tail)
        if (NR == 7) changed = sub(/x0_added = /, "x0_added ≠ ", tail)
        if (NR == 9) changed = sub(/x0_unknown = /, "x0_unknown ≠ ", tail)
        if (NR == 11) changed = sub(/¬\(x0_trailing = true\)/, "(x0_trailing = true)", tail)
        if (NR == 13) changed = sub(/\(7 : Int\)\]/, "(6 : Int)]", tail)
        if (NR == 15) changed = sub(/¬\(x0_reversed = true\)/, "(x0_reversed = true)", tail)
        if (n < 2 || changed != 1) exit 1
        print substr($0, 1, length($0)-length(lines[n])) tail
    }' "$work/subset" > "$work/changed"
tr '\n\037' '\000\n' < "$work/changed" > "$work/false"
coverage "$work/false" 212 3 7
grep '^open ' "$work/report" | cmp - "$expected"

# A constant header cannot establish a length mismatch. A write contract
# with only a reflexive equality cannot establish the untouched suffix.
awk 'NR == 1 || NR == 6 || NR == 7' "$work/subset" |
    sed '1s/x0_n + (13 : Int)/(13 : Int)/;1s/x0_n + (8 : Int), x0_n, (0 : Int)/(8 : Int), (0 : Int), (0 : Int)/' |
    tr '\n\037' '\000\n' > "$work/constant"
coverage "$work/constant" 212 3 1 1
sed -n '3p' "$expected" | grep -Fxq -f - "$work/report"
awk 'NR == 1 || NR == 12 || NR == 13' "$work/subset" |
    sed '1s/(Makoto.Seq.get x0_after b4_i) = (Makoto.Seq.get x0_before b4_i)/(Makoto.Seq.get x0_before b4_i) = (Makoto.Seq.get x0_before b4_i)/' |
    tr '\n\037' '\000\n' > "$work/unframed"
coverage "$work/unframed" 212 3 1 1
sed -n '6p' "$expected" | grep -Fxq -f - "$work/report"

# Flip the final assertion in a disposable copy, authenticate the new
# source and both regenerated archives, and rebind the full proof. The
# independent exporter changes exactly one statement in each inventory.
cp -R "$3" "$work/altered"
badroot=$work/altered/libraries/iroha_version
badpin=$here/source-pinned/iroha_version-v25-reversed.pin
sed 's/!reversed;/reversed;/' "$root/src/version_wire.mkt" > "$badroot/src/version_wire.mkt"
"$driver" lock "$badroot" > "$work/lock"
"$d" selection-lock-v1 "$badpin" | cmp - "$work/lock"
"$d" export-model-v1 "$badroot" "$badpin" --ordinary > "$work/altered-archive"
sed \
    -e 's/sha256:4f96fc01191d7c8e48812da8025af6d803904dac2789938fd4ec9c42cfa3abae/sha256:d115671521f4606369133e0d33172ecbdb68932f7b446323d30c6bcaddbcb3bf/g' \
    -e '2776s/sha256:bd30406d8645ee4a2d4602c154919a67ec7415b357529972ba10e4401b777595/sha256:815a9e968aaa7cb47f3bec9356a0b2d2568f0cc3e7d1bc4870ac222f3f531c66/g' \
    "$wire" > "$work/rebound"
awk -F '"' '$4 != "sha256:d115671521f4606369133e0d33172ecbdb68932f7b446323d30c6bcaddbcb3bf" {exit 1}
    NR == 2776 && ($8 != $16 || $8 != "sha256:815a9e968aaa7cb47f3bec9356a0b2d2568f0cc3e7d1bc4870ac222f3f531c66") {exit 1}
    END {if (NR != 3170) exit 1}' "$work/rebound"
refuse "$check" "$badroot" "$badpin" "$work/rebound" --build-checked
echo 'Checked 3170 linked claims and both ordered inventories. Rejected seven altered goals, two changed definitions, a repinned false assertion and invalid selections.'
