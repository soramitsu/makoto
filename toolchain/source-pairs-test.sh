#!/bin/sh
# Bind nested return fields to the actual payloads of successful option matches.
set -eu
export LC_ALL=C
d=$1
driver=$2
kit=$3
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
pins=$here/source-pinned
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-pairs.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
model=source-model-v53
issue=issue-model-selections-v53
check=source-model-selections-v53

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
    refuse 3 source-model-candidate-v52 "$source" "$work/lock"
    grep -Fxq "open $4" "$work/err"
    "$d" source-model-candidate-v53 "$source" "$work/lock" > "$work/candidate"
    cmp "$pin" "$work/candidate"
    "$d" "$model" "$source" "$pin" > "$work/report"
    grep -Fxq "$count source model obligations verified, including 0 checked weakenings." "$work/report"
    "$d" "$issue" "$source" "$pin" > "$wire"
    test "$(wc -l < "$wire")" -eq "$count"
    test "$(grep -c '"profile":"makoto-model-selection/53","method":[1-9][0-9]*}$' "$wire")" -eq "$count"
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
    refuse 1 source-model-selections-v52 "$source" "$pin" "$wire"
    sed '1s/"method":/"method":0/' "$wire" > "$work/malformed"
    if cmp -s "$wire" "$work/malformed"; then exit 1; fi
    refuse 1 "$check" "$source" "$pin" "$work/malformed" --build
}

verify_package "$pins/pairs" pairs 12 'pairs::select#s36.postcondition.1' f86a98fe58e306dcce33d160ed5328f34dc2eb491b4328408e0ccfeafd750c42

# Exercise each new proof method directly and switch the selector on each row.
sed \
    -e '6s/"method":[0-9]*}/"method":1120}/' \
    "$wire" > "$work/explicit"
wire=$work/explicit
"$d" "$check" "$source" "$pin" "$wire" > "$work/replayed"
grep -Fxq '12 declared library source proofs independently replayed.' "$work/replayed"
for edit in '6s/1120}$/1115}/' ; do
    sed "$edit" "$wire" > "$work/crossed"
    if cmp -s "$wire" "$work/crossed"; then exit 1; fi
    refuse 1 "$check" "$source" "$pin" "$work/crossed" --build
done

# Bind every affected claim to the strengthened, false margin requirement.
badroot=$work/altered
cp -R "$source" "$badroot"
sed 's/v.second.start as int + margin < v.second.end/v.second.start as int + margin + 1 < v.second.end/' "$source/src/pairs.spec.mkt" > "$badroot/src/pairs.spec.mkt"
other=$pins/pairs_wrong.pin
"$driver" lock "$badroot" > "$work/changed.lock"
test "$(cut -d' ' -f2 "$work/changed.lock")" = "$(cut -d' ' -f3 "$other")"
sed \
    -e 's/sha256:82a6eaa9f732d956945882c5c72802801d18404159050405a339b75ba9e2db89/sha256:94c7afb039d34726461fb4095b3f1c9f35bb3bd0dd505b4da779e42549297072/g' \
    -e '1s/sha256:0a9d115b35ebbfb9160d6aa4417b53bd1fba80f6633464402f31fd635ea50fba/sha256:a5a1e3d8c4c884ec8e622026c05505afe6a1a3961e93b683090e7ddc1227d592/g' \
    -e '2s/sha256:9ffb1ca4951622322af25c851e1b4788122f43ae6c977a5b76ecc161160bd940/sha256:4c593af4e73ac3e548a4787409d087b63a6df774ad47be9b2ec50b77572e4496/g' \
    -e '3s/sha256:34bf986467db27728be27327ef38af4d17e60061dca8039d8f2eeb494f427bd5/sha256:e6396487e46f3c59601e75d3d90a77d7fbf3561f62dd9a1b1f04d88a9da406c3/g' \
    -e '5s/sha256:b122226b99b0f4c0214945cf1438e4e61381edfe6d2e5b6d488588f52ed491fb/sha256:9146527221ba21ce86f1fc677b960a3293c3f87c85be5ea704f6bff00a7433c5/g' \
    -e '6s/sha256:62edf241dd8fe9ea67ec26897c3f2f12175b2e9f46e580087d103b2a69a54e51/sha256:0e6fe32623f9c58bd678fe4183f9ee78aaa59611b1de6a1a874c4c029793ce03/g' \
    -e '10s/sha256:0a0d479787ebb41681347e0c695c50cb9240ac1bb2afdc42feada4614d55a9ed/sha256:21bb7d1360e4efd4fb126482c4d72b5017ff2d5e895a2ca4535e955935ace0b4/g' \
    -e '12s/sha256:060b930d88b1a5a3e458b992aefb37f375af93e74a7848b9df5d4a776462de4b/sha256:28380e01055cbc4bf10a4cb3fe3e376e97e76a3f46b04c6b30b3bcf61c3df256/g' \
    "$wire" > "$work/rebound"
test "$(grep -c 'sha256:94c7afb039d34726461fb4095b3f1c9f35bb3bd0dd505b4da779e42549297072' "$work/rebound")" -eq 12
awk -F '"' '$8 != $16 {exit 1} {print $12, $8}' "$work/rebound" > "$work/goals"
test "$(shasum -a 256 < "$work/goals" | cut -d' ' -f1)" = 3cb0994cc564eca4eabac1987d5b5d59a0632b043a3e691445f71f44f527b346
refuse 3 "$model" "$badroot" "$other" --build
grep -Fxq 'open pairs::select#s36.postcondition.1' "$work/err"
refuse 1 "$issue" "$badroot" "$other"
refuse 1 "$check" "$badroot" "$other" "$work/rebound" --build-checked

# These diagnostic subsets of Torii carry no build authority.
root=$kit/libraries/iroha_torii_shared
pin=$pins/torii-v53.pin
previous=$pins/torii-v52.open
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
test "$(wc -l < "$work/subset")" -eq 3
coverage() {
    tr '\n\037' '\000\n' < "$1" > "$work/bytes"
    digest=$(shasum -a 256 < "$work/bytes" | cut -c1-64)
    status=0
    "$d" "archive-coverage-v$2" "$work/bytes" "$digest" > "$work/report" || status=$?
    test "$status" = "$3"
    grep -q "^total $4 .* open $5$" "$work/report"
}
coverage "$work/subset" 266 3 1 1
grep '^open ' "$work/report" | cmp - "$previous"
coverage "$work/subset" 268 0 1 0
grep -q ' selected_fields 1 ' "$work/report"

# Drop a guard, constructor, alias or return equation. The remaining
# premises keep their original row numbers and exact spellings.
reject_changed() {
    if cmp -s "$work/subset" "$work/changed"; then exit 1; fi
    coverage "$work/changed" 268 3 1 1
    grep '^open ' "$work/report" | cmp - "$previous"
}
for row in 37 141 144 146 147 149 151 154 266 280 302 306 308 317 319; do
    awk -F '\037' -v row="$row" 'BEGIN {OFS=FS}
        NR == 3 {
            if (index($(row+1), "  (h" row " : ") != 1) exit 1
            $(row+1)="  (h" row " : (0 : Int) = (0 : Int)) →"
        } {print}' "$work/subset" > "$work/changed"
    reject_changed
done

# Index the full statement, including both nested record projections.
for mutation in guard constructor alias record bound path negated; do
    awk -F '\037' -v m="$mutation" 'BEGIN {OFS=FS}
        NR == 3 {
            if (NF != 322) exit 1
            if (m == "guard") sub(/= true/, "= false", $147)
            if (m == "constructor") sub(/x0s3_v/, "x0s4_v", $148)
            if (m == "alias") sub(/x0s3_v/, "x0s4_v", $150)
            if (m == "record") sub(/f_block := x0_block/, "f_block := x0_world", $318)
            if (m == "bound") sub(/\(41 : Int\)/, "(42 : Int)", $NF)
            if (m == "path") sub(/b0_c\.f_block\.f_start \+/, "b0_c.f_world.f_start +", $NF)
            if (m == "negated") $NF="  ¬(" substr($NF,3) ")"
        } {print}' "$work/subset" > "$work/changed"
    reject_changed
done
echo 'Verified all 12 Pairs claims and the Torii nested return contract. Rejected changed guards, payloads, fields, limits, selections and a false source postcondition.'
