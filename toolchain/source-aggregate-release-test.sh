#!/bin/sh
# Compare independent pins for a library and two fully rebound false sources.
set -eu
export LC_ALL=C
d=$1
driver=$2
kit=$3
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
pins=$here/source-pinned/ports
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-aggregate-release.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
pin=$pins/polyval-v23.pin
orig=$kit/libraries/polyval
root=$work/polyval
wire=$work/issued
cp -R "$orig" "$root"
refuse() {
    rc=0
    "$d" "$@" > "$work/refused" 2> "$work/err" || rc=$?
    if [ "$rc" != 1 ] || [ -s "$work/refused" ]; then
        cat "$work/err" >&2
        exit 1
    fi
}
"$driver" lock "$root" > "$work/lock"
cmp "$work/lock" "$kit/locks/polyval"
"$d" source-archive-candidate-v23 "$root" "$work/lock" > "$work/candidate"
cmp "$pin" "$work/candidate"
"$d" issue-selections-v23 "$root" "$pin" > "$wire"
test "$(wc -l < "$wire")" -eq 166
"$d" source-selections-v23 "$root" "$pin" "$wire" > "$work/out"
grep -Fxq '166 declared library source proofs independently replayed.' "$work/out"

# Every new code is required at least once. The damaged receipts keep
# the original goal and package identities, changing only the method.
for method in 350 351 352 353 354; do
    grep -q "\"profile\":\"makoto-source-selection/23\",\"method\":$method}\$" "$wire"
    sed "s/\"method\":$method}/\"method\":355}/" "$wire" > "$work/bad"
    refuse source-selections-v23 "$root" "$pin" "$work/bad" --build
done
sed 's/"method":350}/"method":351}/' "$wire" > "$work/bad"
refuse source-selections-v23 "$root" "$pin" "$work/bad" --build-checked
refuse source-selections-v20 "$root" "$pins/polyval-v20.pin" "$wire"

changed() {
    altered=$pins/$1.pin
    "$driver" lock "$root" > "$work/newlock"
    printf 'makoto-seed/1 %s\n' "$(cut -d' ' -f3 "$altered")" | cmp - "$work/newlock"
    rc=0
    "$d" source-archive-v23 "$root" "$altered" > "$work/report" || rc=$?
    test "$rc" = 3
    grep -Fxq "open $2" "$work/report"
    grep -q '^total 166 .* open 1$' "$work/report"
    refuse issue-selections-v23 "$root" "$altered"
    refuse source-selections-v23 "$root" "$altered" "$work/rebound" --build
    refuse source-selections-v23 "$root" "$altered" "$work/rebound" --build-checked
}

# Base and goal identities are from the independent S0 statement export.
# Swapping the output words changes only the return expression.
sed 's/little_bytes(state.low, state.high)/little_bytes(state.high, state.low)/' \
    "$orig/src/polyval.mkt" > "$root/src/polyval.mkt"
sed -e 's/353f0bf29975ffecca00710d4648ce12c9d91a692e7cbb6f106f7008e3f172aa/8421a0c6563b6706c81c1a4ae2b56d1cbb2f0626b29cd4784b45b9c33966c111/g' \
    -e 's/010b814adc512f72aa513fea24ea20c2e733afc8934857ead8622d21c43484e8/4253ec2b096703055d40722c2b77f6fda8732a5773e68419010017daaac76cb4/g' "$wire" > "$work/rebound"
test "$(grep -c '8421a0c6563b6706c81c1a4ae2b56d1cbb2f0626b29cd4784b45b9c33966c111' "$work/rebound")" -eq 166
grep -q '4253ec2b096703055d40722c2b77f6fda8732a5773e68419010017daaac76cb4' "$work/rebound"
changed polyval-crossed-v23 'polyval::finalize#s3.postcondition.1'

# Zeroing the last input byte changes two example obligations.
cp "$orig/src/polyval.mkt" "$root/src/polyval.mkt"
sed 's/0, 0, 0, 128\])/0, 0, 0, 0])/' "$orig/src/polyval.spec.mkt" > "$root/src/polyval.spec.mkt"
sed -e 's/353f0bf29975ffecca00710d4648ce12c9d91a692e7cbb6f106f7008e3f172aa/3b68264eda34d07572fc44191f3d53369715357108ce72a2093c5ad8ee82f145/g' \
    -e 's/15c4e21364a70e92d623ec6112815596c3af6db61e8760f4c351b9024bb40cc9/cf99bf06d6be70bcce0f285edd355cc68fe470e09e4e0829e0eb493d1fe9246e/g' \
    -e 's/236d7f512df4564bc23d7c4597c17762420391cfa8f2058fbb0b860b968b2ff7/49a35acd6030f77fbc67810b49adcc49419c648594dd66dcaed1ba58a44f63c8/g' "$wire" > "$work/rebound"
test "$(grep -c '3b68264eda34d07572fc44191f3d53369715357108ce72a2093c5ad8ee82f145' "$work/rebound")" -eq 166
grep -q 'cf99bf06d6be70bcce0f285edd355cc68fe470e09e4e0829e0eb493d1fe9246e' "$work/rebound"
grep -q '49a35acd6030f77fbc67810b49adcc49419c648594dd66dcaed1ba58a44f63c8' "$work/rebound"
changed polyval-zero-v23 'polyval::@example12#d.example.2'
echo 'Replayed 166 POLYVAL claims. Refused changed methods and two rebound false proofs.'
