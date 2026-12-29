#!/bin/sh
# Keep the observed assertion separate from the ordinary claim used in replay.
set -eu
export LC_ALL=C
d=$1
driver=$2
kit=$3
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
pins=$here/source-pinned
pin=$pins/observations.pin
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-observations.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
root=$work/observations
wire=$work/proof
model=source-model-v10
issue=issue-model-selections-v10
check=source-model-selections-v10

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

cp -R "$pins/observations" "$root"
"$driver" lock "$root" > "$work/lock"
refuse 1 source-model-candidate-v9 "$root" "$work/lock"
"$d" source-model-candidate-v10 "$root" "$work/lock" > "$work/candidate"
cmp "$pin" "$work/candidate"
"$d" "$model" "$root" "$pin" > "$work/report"
grep -q '^total 7 established 5 .* concrete 2 .* open 0$' "$work/report"
grep -Fxq '7 source model obligations verified, including 1 checked weakenings.' "$work/report"
"$d" "$issue" "$root" "$pin" > "$wire"
test "$(wc -l < "$wire")" -eq 7
test "$(grep -c '"profile":"makoto-model-selection/10","method":[1-9][0-9]*}$' "$wire")" -eq 7
# All seven release identities come from the independent observation.
# The third claim has one extra hypothesis in its published form.
awk -F '"' '(NR == 3) != ($8 != $16) {exit 1} {print $12, $8, $16}' "$wire" > "$work/goals"
test "$(shasum -a 256 < "$work/goals" | cut -d' ' -f1)" = b7374a58fca5d907156e14cba1494e88b964289237ef8c2577544ea85288aba8
"$d" "$check" "$root" "$pin" "$wire" > "$work/replayed"
grep -Fxq '7 declared library source proofs independently replayed.' "$work/replayed"
for action in build build-checked; do
    "$d" "$check" "$root" "$pin" "$wire" "--$action" > "$work/verified.c"
    "$driver" "$action-locked" "$root" "$work/lock" > "$work/locked.c"
    cmp "$work/verified.c" "$work/locked.c"
    "${CC:-cc}" -std=c11 -Werror=return-type -Werror=incompatible-pointer-types -DMAKOTO_TEST "$work/verified.c" -o "$work/test"
    "$work/test"
done
refuse 1 source-model-selections-v9 "$root" "$pin" "$wire"
# Substituting a published hash for the ordinary goal cannot discharge it.
sed '3s/sha256:f3f3fe5aeae002a0ebcb878fcd43bc11da843e25bb23103f19eed1fd33611936/sha256:c94d4dcdc87dce935ff6457cddb1e573275074244b80182bdd7c35950dd1800e/' "$wire" > "$work/swapped"
if cmp -s "$wire" "$work/swapped"; then exit 1; fi
refuse 1 "$check" "$root" "$pin" "$work/swapped" --build
sed '3s/"method":/"method":0/' "$wire" > "$work/malformed"
refuse 1 "$check" "$root" "$pin" "$work/malformed" --build-checked

# Flip just the assertion. Its observed values must be identical, its two
# statement digests must change, and retrying the old method must fail.
other=$pins/observations_wrong.pin
src=src/observations.mkt
sed 's/assert ok /assert !ok /' "$pins/observations/$src" > "$root/$src"
"$driver" lock "$root" > "$work/changed.lock"
test "$(cut -d' ' -f2 "$work/changed.lock")" = "$(cut -d' ' -f3 "$other")"
refuse 3 "$model" "$root" "$other" --build
grep -Fxq 'open observations::simultaneous_values#s4.assert.1' "$work/err"
refuse 1 "$issue" "$root" "$other"
sed \
    -e 's/sha256:f9b14b6d815c1537d504af3090ad93ac650ea7fac25495dcd2aedc1d3c4e85b1/sha256:a42cd2b2420fbe51fd7ad939c9de1eb7c2306da90c70d2c0dfffa219d4f9dcd6/g' \
    -e '3s/sha256:c94d4dcdc87dce935ff6457cddb1e573275074244b80182bdd7c35950dd1800e/sha256:8fb1862c6407d803616cd8672ca47a1aa927a7dc2063d9e918cf6de314fbfdf0/g' \
    -e '3s/sha256:f3f3fe5aeae002a0ebcb878fcd43bc11da843e25bb23103f19eed1fd33611936/sha256:059a409af8a517317c69344ced706d29efd365490a2175f304ceaab0ce89035c/g' \
    "$wire" > "$work/rebound"
test "$(grep -c 'sha256:a42cd2b2420fbe51fd7ad939c9de1eb7c2306da90c70d2c0dfffa219d4f9dcd6' "$work/rebound")" -eq 7
refuse 1 "$check" "$root" "$other" "$work/rebound" --build-checked

# Five observations are now renderable. The two arithmetic claims and
# all five assertions still require ordinary proofs before emission.
library=$kit/libraries/module_lattice
frame=$pins/observed_lattice.pin
"$driver" lock "$library" > "$work/linked.lock"
cmp "$kit/locks/module_lattice" "$work/linked.lock"
test "$(cut -d' ' -f2 "$work/linked.lock")" = "$(cut -d' ' -f3 "$frame")"
refuse 3 "$model" "$library" "$frame" --build-checked
cmp "$pins/module_lattice.open" "$work/err"
test "$(wc -l < "$work/err")" -eq 7
echo 'Verified seven claims, one checked weakening and refusal of the seven outstanding library claims.'
