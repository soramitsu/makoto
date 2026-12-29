#!/bin/sh
# Nested conditional lemmas and typed local byte bindings.
set -eu
export LC_ALL=C
d=$1
driver=$2
kit=$3
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
pins=$here/source-pinned
pin=$pins/forks.pin
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-forks.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
root=$work/forks
wire=$work/proof
model=source-model-v13
issue=issue-model-selections-v13
check=source-model-selections-v13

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

cp -R "$pins/forks" "$root"
"$driver" lock "$root" > "$work/lock"
refuse 1 source-model-candidate-v12 "$root" "$work/lock"
"$d" source-model-candidate-v13 "$root" "$work/lock" > "$work/candidate"
cmp "$pin" "$work/candidate"
"$d" "$model" "$root" "$pin" > "$work/report"
grep -q '^total 19 established 11 .* repeated_reads 1 .*open 0$' "$work/report"
grep -Fxq '19 source model obligations verified, including 0 checked weakenings.' "$work/report"
"$d" "$issue" "$root" "$pin" > "$wire"
test "$(wc -l < "$wire")" -eq 19
test "$(grep -c '"profile":"makoto-model-selection/13","method":[1-9][0-9]*}$' "$wire")" -eq 19
test "$(grep -c '"method":390}$' "$wire")" -eq 1
# Compare ordered identities against the nineteen independently verified S0 claims.
awk -F '"' '$8 != $16 {exit 1} {print $12, $8}' "$wire" > "$work/goals"
test "$(shasum -a 256 < "$work/goals" | cut -d' ' -f1)" = aac53ba6048e51ab1e224194d5655e33c238edd9ddb2f0c36fc74106a265e1bd
"$d" "$check" "$root" "$pin" "$wire" > "$work/replayed"
grep -Fxq '19 declared library source proofs independently replayed.' "$work/replayed"
for action in build build-checked; do
    "$d" "$check" "$root" "$pin" "$wire" "--$action" > "$work/verified.c"
    "$driver" "$action-locked" "$root" "$work/lock" > "$work/locked.c"
    cmp "$work/verified.c" "$work/locked.c"
    "${CC:-cc}" -std=c11 -Werror=return-type -Werror=incompatible-pointer-types -DMAKOTO_TEST "$work/verified.c" -o "$work/test"
    "$work/test"
done
refuse 1 source-model-selections-v12 "$root" "$pin" "$wire"
sed '15s/"method":/"method":0/' "$wire" > "$work/malformed"
if cmp -s "$wire" "$work/malformed"; then exit 1; fi
refuse 1 "$check" "$root" "$pin" "$work/malformed" --build

# The middle arm includes 10. Rebind every changed proposition to
# the false assertion, keeping each selection unchanged.
spec=src/forks.proof.mkt
other=$pins/forks_wrong.pin
sed 's/assert 10 <= n/assert 11 <= n/' "$pins/forks/$spec" > "$root/$spec"
"$driver" lock "$root" > "$work/changed.lock"
test "$(cut -d' ' -f2 "$work/changed.lock")" = "$(cut -d' ' -f3 "$other")"
refuse 3 source-model-candidate-v13 "$root" "$work/changed.lock"
refuse 3 "$model" "$root" "$other" --build
grep -Fxq 'open forks::interval#s3.assert.1' "$work/err"
refuse 1 "$issue" "$root" "$other"
sed \
    -e 's/sha256:5d682b1398c0404a89e93039970ee783fa12caacedcba144e0e07bd5a123704a/sha256:a50c667ff9e63e41469f8aa46bc22b51ce798a36ac3612f73a7aaa73f9c77731/g' \
    -e '2s/sha256:a92e53b49d2383bc8eaf4feedc4ff8d158433fd87725c39b7c6263fdb84c2110/sha256:ef2925cf83ce534aaca35860c725aea06ab6d8d1b3af5ef88f22c382235cc2df/g' \
    -e '4s/sha256:a9a7552ce5f279be98228436e912977cde7d2d82d7e2b5d48c2c03f0bfe3653b/sha256:26c6261117c5046688373598867576356d7c4ddd317f9380b71b43ae55adb1bf/g' \
    "$wire" > "$work/rebound"
test "$(grep -c 'a50c667ff9e63e41469' "$work/rebound")" -eq 19
refuse 1 "$check" "$root" "$other" "$work/rebound" --build-checked

# Every declaration and statement in the hex archive is
# pinned to the ordinary source inventory. Keep the remaining failures
# visible by ID and require the verifier to withhold code.
module=$kit/libraries/hex
"$driver" lock "$module" > "$work/hex.lock"
cmp "$kit/locks/hex" "$work/hex.lock"
refuse 1 source-model-candidate-v12 "$module" "$work/hex.lock"
refuse 3 "$model" "$module" "$pins/hex.pin" --build-checked
cmp "$pins/hex.open" "$work/err"
test "$(wc -l < "$work/err")" -eq 58
echo 'Verified nineteen claims, refused the false middle arm and confirmed the 58 open hex obligations.'
