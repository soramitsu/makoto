#!/bin/sh
# Nested record domains, guarded options and independent checks on Torii.
set -eu
export LC_ALL=C
d=$1
driver=$2
kit=$3
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
pins=$here/source-pinned
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-parcels.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
model=source-model-v50
issue=issue-model-selections-v50
check=source-model-selections-v50

refuse() {
    expected=$1
    shift
    status=0
    "$d" "$@" > "$work/out" 2> "$work/err" || status=$?
    if [ "$status" != "$expected" ] || [ -s "$work/out" ]; then
        cat "$work/err" >&2
        echo "Expected refusal $expected without output from $*" >&2
        exit 1
    fi
}

# Compare ordered identities with independent S0 releases. The selection
# methods and all requested compiler outputs are checked separately.
verify_package() {
    source=$1
    name=$2
    count=$3
    pin=$pins/$name.pin
    wire=$work/$name.wire
    "$driver" lock "$source" > "$work/lock"
    refuse 3 source-model-candidate-v49 "$source" "$work/lock"
    grep -Fxq "open $4" "$work/err"
    "$d" source-model-candidate-v50 "$source" "$work/lock" > "$work/candidate"
    cmp "$pin" "$work/candidate"
    "$d" "$model" "$source" "$pin" > "$work/report"
    grep -Fxq "$count source model obligations verified, including 0 checked weakenings." "$work/report"
    "$d" "$issue" "$source" "$pin" > "$wire"
    test "$(wc -l < "$wire")" -eq "$count"
    test "$(grep -c '"profile":"makoto-model-selection/50","method":[1-9][0-9]*}$' "$wire")" -eq "$count"
    awk -F '"' '$8 != $16 {exit 1} {print $12, $8}' "$wire" > "$work/goals"
    test "$(shasum -a 256 < "$work/goals" | cut -d' ' -f1)" = "$5"
    "$d" "$check" "$source" "$pin" "$wire" > "$work/replayed"
    grep -Fxq "$count declared library source proofs independently replayed." "$work/replayed"
    for action in build build-checked; do
        "$d" "$check" "$source" "$pin" "$wire" "--$action" > "$work/verified.c"
        "$driver" "$action-locked" "$source" "$work/lock" > "$work/locked.c"
        cmp "$work/verified.c" "$work/locked.c"
        "${CC:-cc}" -std=c11 -Werror=return-type -Werror=incompatible-pointer-types -DMAKOTO_TEST "$work/verified.c" -o "$work/test"
        "$work/test"
    done
    refuse 1 source-model-selections-v49 "$source" "$pin" "$wire"
    sed '1s/"method":/"method":0/' "$wire" > "$work/malformed"
    if cmp -s "$wire" "$work/malformed"; then exit 1; fi
    refuse 1 "$check" "$source" "$pin" "$work/malformed" --build
}

verify_package "$pins/parcels" parcels 14 'parcels::short_and_reversed#s8.assert.1' 4fc46766873c38be3b2bda0da4cfb4aa43e98b53f0e488ab811b6fcd82fd8f71

# Exercise each new proof method directly and switch the selector on each row.
sed \
    -e '5s/"method":[0-9]*}/"method":1093}/' \
    -e '6s/"method":[0-9]*}/"method":1091}/' \
    -e '7s/"method":[0-9]*}/"method":1090}/' \
    "$wire" > "$work/explicit"
wire=$work/explicit
"$d" "$check" "$source" "$pin" "$wire" > "$work/replayed"
grep -Fxq '14 declared library source proofs independently replayed.' "$work/replayed"
for edit in '5s/1093}$/1092}/' '6s/1091}$/1090}/' '7s/1090}$/1091}/' ; do
    sed "$edit" "$wire" > "$work/crossed"
    if cmp -s "$wire" "$work/crossed"; then exit 1; fi
    refuse 1 "$check" "$source" "$pin" "$work/crossed" --build
done

# Bind the changed assertion to its fresh source lock and goal identity.
badroot=$work/altered
cp -R "$source" "$badroot"
sed 's/b == None;/b != None;/' "$source/src/parcels.mkt" > "$badroot/src/parcels.mkt"
other=$pins/parcels_wrong.pin
"$driver" lock "$badroot" > "$work/changed.lock"
test "$(cut -d' ' -f2 "$work/changed.lock")" = "$(cut -d' ' -f3 "$other")"
sed \
    -e 's/sha256:8c8e93658f1108f6f13c04ee25b02a825f47192119e93ea036d8a84f6f517a60/sha256:92be7e9ea395ee2ac50693126f363c18035905135472531ea71a342882bff89e/g' \
    -e '6s/sha256:11bb80130e3c2bee7900885ca20f6571743694173a145e1b7456527ad0fa1169/sha256:44f747880361980839d688072559d2de93e8a08527c7688e6a98c3e4366c3199/g' \
    "$wire" > "$work/rebound"
test "$(grep -c 'sha256:92be7e9ea395ee2ac50693126f363c18035905135472531ea71a342882bff89e' "$work/rebound")" -eq 14
awk -F '"' '$8 != $16 {exit 1} {print $12, $8}' "$work/rebound" > "$work/goals"
test "$(shasum -a 256 < "$work/goals" | cut -d' ' -f1)" = 675edcb1f899c1e2855f9bf754c81280369ac0f3488dcfa54e449e7871a3a828
refuse 3 "$model" "$badroot" "$other" --build
grep -Fxq 'open parcels::short_and_reversed#s8.assert.1' "$work/err"
refuse 1 "$issue" "$badroot" "$other"
refuse 1 "$check" "$badroot" "$other" "$work/rebound" --build-checked

# These diagnostic subsets of Torii carry no build authority.
root=$kit/libraries/iroha_torii_shared
pin=$pins/torii-v50.pin
previous=$pins/torii-v49.open
"$driver" lock "$root" > "$work/lock"
cmp "$work/lock" "$kit/locks/iroha_torii_shared"
"$d" export-model-v1 "$root" "$pin" --ordinary > "$work/archive"
test "sha256:$(shasum -a 256 < "$work/archive" | cut -c1-64)" = "$(cut -d' ' -f4 "$pin")"
tr '\000\n' '\n\037' < "$work/archive" > "$work/rows"
tr '\n\037' '\000\n' < "$work/rows" | cmp - "$work/archive"
awk 'NR == FNR {want[$2] = 1; next}
     FNR == 1 {print; next}
     FNR % 2 == 0 {keep = ($0 in want)}
     keep {print}' "$previous" "$work/rows" > "$work/subset"
test "$(wc -l < "$work/subset")" -eq 11
coverage() {
    tr '\n\037' '\000\n' < "$1" > "$work/bytes"
    digest=$(shasum -a 256 < "$work/bytes" | cut -c1-64)
    status=0
    "$d" "archive-coverage-v$2" "$work/bytes" "$digest" > "$work/report" || status=$?
    test "$status" = "$3"
    grep -q "^total $4 .* open $5$" "$work/report"
}
coverage "$work/subset" 260 3 5 5
grep '^open ' "$work/report" | cmp - "$previous"
coverage "$work/subset" 262 0 5 0
for item in 'nested_domains 2' 'joint_refusals 1' 'guarded_totals 1' 'composed_writes 1'; do
    grep -q " $item " "$work/report"
done

# Reverse every newly discharged proposition, preserving premises.
awk -F '\037' 'BEGIN {OFS=FS} NR > 1 && NR % 2 == 1 {
    if (substr($NF,1,2)=="  ") $NF="  ¬(" substr($NF,3) ")"
    else $NF="¬(" $NF ")"
} {print}' "$work/subset" > "$work/negated"
coverage "$work/negated" 262 3 5 5
grep '^open ' "$work/report" | cmp - "$previous"

# Remove a necessary precondition from each proof and change one
# nested record field to a negative bound in each closed example.
awk -F '\037' 'BEGIN {OFS=FS; split("64 37 10", missing, " ")}
    NR > 1 && NR % 2 == 1 {
        i=(NR-1)/2
        if (i <= 3) {
            row=missing[i]
            if (index($(row+1), "  (h" row " : ") != 1) exit 1
            $(row+1)="  (h" row " : (0 : Int) = (0 : Int)) →"
        } else if (!sub(/f_start := \(0 : Int\)/, "f_start := (-1 : Int)", $NF)) exit 1
    }
    {print}' "$work/subset" > "$work/weaker"
coverage "$work/weaker" 262 3 5 5
grep '^open ' "$work/report" | cmp - "$previous"

# Verify each definition dependency separately. In particular, the
# second write must preserve the bytes placed by the first.
head -n 2 "$previous" > "$work/two"
sed -n '2p' "$previous" > "$work/one"
for mutation in fits offset wrote; do
    awk -F '\037' -v m="$mutation" 'BEGIN {OFS=FS}
        NR == 1 {
            found = 0
            for (i=1; i<NF; i++) {
                if (m == "offset" && index($i, "def m_frame.sf_offset ")==1) {
                    $(i+1)="  (41 : Int)"; found++
                }
                if (m == "fits" && index($i, "def m_frame.sf_fits ")==1) {
                    $(i+1)="  False"; found++
                }
                if (m == "wrote" && index($i, "def m_payload.sf_wrote ")==1) {
                    $(i+1)="  True"; found++
                }
            }
            if (found != 1) exit 1
        }
        NR == 1 || (NR <= 5 && (m != "wrote" || NR >= 4)) {print}' "$work/subset" > "$work/changed"
    if [ "$mutation" = wrote ]; then
        coverage "$work/changed" 262 3 1 1
        grep '^open ' "$work/report" | cmp - "$work/one"
    else
        coverage "$work/changed" 262 3 2 2
        grep '^open ' "$work/report" | cmp - "$work/two"
    fi
done
echo 'Replayed 14 Parcels statements and five selected Torii goals. Rejected a false source assertion, changed records and declarations, missing assumptions, negations and invalid selections.'
