#!/bin/sh
# Match the independent export of the complete three-library source graph.
set -eu
export LC_ALL=C
d=$1
driver=$2
kit=$3
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
pins=$here/source-pinned
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-sizes.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
root=$work/soranet_pq
pin=$pins/soranet_pq.pin
wire=$work/selections
issue=issue-model-selections-v8
check=source-model-selections-v8
model=source-model-v8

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

for library in keccak sha3 soranet_pq; do
    cp -R "$kit/libraries/$library" "$work/$library"
done
"$driver" lock "$root" > "$work/lock"
cmp "$kit/locks/soranet_pq" "$work/lock"
# Version 7 requires a constant loan. This graph uses the narrower
# slice bound even though its root manifest selects language 0.2.
refuse 1 source-model-candidate-v7 "$root" "$work/lock"
"$d" source-model-candidate-v8 "$root" "$work/lock" > "$work/candidate"
cmp "$pin" "$work/candidate"
"$d" "$model" "$root" "$pin" > "$work/report"
grep -q '^total 535 .* constant_updates 6 sizes_option 12 sizes_closed 11 .*open 0$' "$work/report"
grep -Fxq '535 source model obligations verified, including 0 checked weakenings.' "$work/report"
"$d" "$issue" "$root" "$pin" > "$wire"
test "$(wc -l < "$wire")" -eq 535
test "$(grep -c '"profile":"makoto-model-selection/8","method":312}$' "$wire")" -eq 12
test "$(grep -c '"profile":"makoto-model-selection/8","method":313}$' "$wire")" -eq 6
test "$(grep -c '"profile":"makoto-model-selection/8","method":314}$' "$wire")" -eq 11
# The ordered id and goal pairs were independently extracted from
# the original 535-obligation release. This graph has no weakenings.
awk -F '"' '$8 != $16 {exit 1} {print $12, $8}' "$wire" > "$work/goals"
test "$(shasum -a 256 < "$work/goals" | cut -d' ' -f1)" = 0b7e717dc30e0de569e3b9ade08a8ddaaeee81ee0b2056f0894895a60cd9f894
"$d" "$check" "$root" "$pin" "$wire" > "$work/replayed"
grep -Fxq '535 declared library source proofs independently replayed.' "$work/replayed"

# Replay first, then compare both emissions with the independently locked build.
for action in build build-checked; do
    "$d" "$check" "$root" "$pin" "$wire" "--$action" > "$work/verified.c"
    "$driver" "$action-locked" "$root" "$work/lock" > "$work/locked.c"
    cmp "$work/verified.c" "$work/locked.c"
    "${CC:-cc}" -std=c11 -Werror=return-type -Werror=incompatible-pointer-types -DMAKOTO_TEST "$work/verified.c" -o "$work/test"
    "$work/test"
done

refuse 1 source-model-selections-v6 "$root" "$pin" "$wire"
for edit in '404s/"method":312}/"method":314}/' '519s/"method":314}/"method":0314}/'; do
    sed "$edit" "$wire" > "$work/malformed"
    if cmp -s "$wire" "$work/malformed"; then exit 1; fi
    refuse 1 "$check" "$root" "$pin" "$work/malformed" --build
done

# Each source edit has a fresh independently exported pair of archives.
# Rebind every affected goal and its ordinary identity while keeping the
# selected procedures. Denial must persist even with current metadata.
changed() {
    other=$pins/$1.pin
    "$driver" lock "$root" > "$work/changed.lock"
    test "$(cut -d' ' -f2 "$work/changed.lock")" = "$(cut -d' ' -f3 "$other")"
    refuse 3 "$model" "$root" "$other" --build
    grep -Fxq "open $2" "$work/err"
    refuse 1 "$issue" "$root" "$other"
    test "$(grep -c "$3" "$work/rebound")" -eq 535
    refuse 1 "$check" "$root" "$other" "$work/rebound" --build-checked
}

body=src/soranet_kem.mkt
spec=src/soranet_kem.spec.mkt
orig=$kit/libraries/soranet_pq
sed 's/public_key: 1184,/public_key: 1185,/' "$orig/$body" > "$root/$body"
sed -e 's/8167332c506ab31c3e0d19072199c4bf4969fe75fce93cc9a1cedaa21b88dbe9/e84f306e6108012799299293d8b428ce39a036125b9eab294d4f96ff8f431e69/g' \
    -e '404s/f77d3c7c458299f79afae7b638083f4294a0ee3ba228831cb18810e9edaedb68/1ee5a62829ac1a17449124df2b9782bdb13b5cd368e5885b8147dedd36789e71/g' \
    "$wire" > "$work/rebound"
grep -q '"goal":"sha256:1ee5a62829ac1a17.*"ordinary":"sha256:1ee5a62829ac1a17' "$work/rebound"
changed soranet_wrong_width 'soranet_kem::parameters#s8.postcondition.1' e84f306e61080127

cp "$orig/$body" "$root/$body"
sed 's/public_key(2, canonical_bytes(), 1568) == true;/public_key(2, canonical_bytes(), 1567) == true;/' "$orig/$spec" > "$root/$spec"
sed -e 's/8167332c506ab31c3e0d19072199c4bf4969fe75fce93cc9a1cedaa21b88dbe9/8c05b2cdb56228707d82b5188c4f150ec948579cf1db1842da1b0b8c238bcbf9/g' \
    -e '518s/824b548606b40183888145aebe2a0a8d5a6053b19ade356d0d3def6e1324f2d0/546da216be8b2a5c0be02613cc34fd3e8b7a5f0dec1fdfe34d209b9dec929121/g' \
    -e '519s/bce2ea201a4e1c76f22448b8b3afc2a73e5774f1af70ca9c27ffb87876894676/efd81f67b5534a3d6d4ff51c795f6ecea1ae9387c3cbf3bfaa82d7bb141c1dc8/g' \
    "$wire" > "$work/rebound"
grep -q '"goal":"sha256:546da216be8b2a5c.*"ordinary":"sha256:546da216be8b2a5c' "$work/rebound"
grep -q '"goal":"sha256:efd81f67b5534a3d.*"ordinary":"sha256:efd81f67b5534a3d' "$work/rebound"
changed soranet_wrong_example 'soranet_kem::@example12#d.example.2' 8c05b2cdb5622870
echo 'Verified 535 linked source claims and rejected both fully rebound false width proofs.'
