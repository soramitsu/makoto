#!/bin/sh
# Enum constructors, terminal option matches and disjoint alternatives.
set -eu
export LC_ALL=C
d=$1
driver=$2
kit=$3
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
pins=$here/source-pinned
pin=$pins/choices.pin
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-choices.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
root=$work/choices
wire=$work/proof
model=source-model-v14
issue=issue-model-selections-v14
check=source-model-selections-v14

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

cp -R "$pins/choices" "$root"
"$driver" lock "$root" > "$work/lock"
refuse 3 source-model-candidate-v13 "$root" "$work/lock"
grep -Fxq 'open choices::choose#d.lemma.1' "$work/err"
"$d" source-model-candidate-v14 "$root" "$work/lock" > "$work/candidate"
cmp "$pin" "$work/candidate"
"$d" "$model" "$root" "$pin" > "$work/report"
grep -q '^total 12 established 0 .* absent_cases 1 terminal_choices 2 binary_enums 1 closed_choices 1 .*open 0$' "$work/report"
grep -Fxq '12 source model obligations verified, including 0 checked weakenings.' "$work/report"
"$d" "$issue" "$root" "$pin" > "$wire"
test "$(wc -l < "$wire")" -eq 12
test "$(grep -c '"profile":"makoto-model-selection/14","method":[1-9][0-9]*}$' "$wire")" -eq 12
test "$(grep -c '"method":520}$' "$wire")" -eq 1
test "$(grep -c '"method":521}$' "$wire")" -eq 2
test "$(grep -c '"method":522}$' "$wire")" -eq 1
test "$(grep -c '"method":523}$' "$wire")" -eq 1
# Compare ordered identities against the twelve independently verified S0 claims.
awk -F '"' '$8 != $16 {exit 1} {print $12, $8}' "$wire" > "$work/goals"
test "$(shasum -a 256 < "$work/goals" | cut -d' ' -f1)" = f1c5c654267c2a9f7c74072edaf0633ac2f8a2699462edd1718cb9189af17534
"$d" "$check" "$root" "$pin" "$wire" > "$work/replayed"
grep -Fxq '12 declared library source proofs independently replayed.' "$work/replayed"
for action in build build-checked; do
    "$d" "$check" "$root" "$pin" "$wire" "--$action" > "$work/verified.c"
    "$driver" "$action-locked" "$root" "$work/lock" > "$work/locked.c"
    cmp "$work/verified.c" "$work/locked.c"
    "${CC:-cc}" -std=c11 -Werror=return-type -Werror=incompatible-pointer-types -DMAKOTO_TEST "$work/verified.c" -o "$work/test"
    "$work/test"
done
refuse 1 source-model-selections-v13 "$root" "$pin" "$wire"
sed '1s/"method":/"method":0/' "$wire" > "$work/malformed"
if cmp -s "$wire" "$work/malformed"; then exit 1; fi
refuse 1 "$check" "$root" "$pin" "$work/malformed" --build

sed 's/"method":522}/"method":521}/' "$wire" > "$work/wrong"
refuse 1 "$check" "$root" "$pin" "$work/wrong" --build-checked

# The High branch selects n+1. Rebind both the source and claim
# identities after changing the conclusion to n+2.
spec=src/choices.proof.mkt
other=$pins/choices_wrong.pin
sed 's/n + 1/n + 2/' "$pins/choices/$spec" > "$root/$spec"
"$driver" lock "$root" > "$work/changed.lock"
test "$(cut -d' ' -f2 "$work/changed.lock")" = "$(cut -d' ' -f3 "$other")"
refuse 3 source-model-candidate-v14 "$root" "$work/changed.lock"
refuse 3 "$model" "$root" "$other" --build
grep -Fxq 'open choices::choose#d.lemma.1' "$work/err"
refuse 1 "$issue" "$root" "$other"
sed \
    -e 's/sha256:dddab60edb7b67045117c746d034b805035b3c1f316f8a54a36f97db8c723aa2/sha256:117c343714817b25e7219029c5b57472d6ccbcd339ab4bae51a33f6d5b00ed84/g' \
    -e '1s/sha256:24b3d54fa7ecb733dac8022d6544c2c59bafa20ffdc0d279181354985d911b20/sha256:4ef19106445f0f305bac23477f5cc7fefbd1f5e81c33db3cd247295c92d4e549/g' \
    "$wire" > "$work/rebound"
test "$(grep -c '117c343714817b25e72' "$work/rebound")" -eq 12
refuse 1 "$check" "$root" "$other" "$work/rebound" --build-checked

# Reuse the pinned ordinary hex declarations, statement order and both
# archive hashes under the new profile. Every unproved goal blocks code.
module=$kit/libraries/hex
"$driver" lock "$module" > "$work/hex.lock"
cmp "$kit/locks/hex" "$work/hex.lock"
sed 's@model/13 archive-coverage-v188@model/14 archive-coverage-v190@' "$pins/hex.pin" > "$work/hex.pin"
refuse 3 "$model" "$module" "$work/hex.pin" --build-checked
cmp "$pins/hex-v14.open" "$work/err"
test "$(wc -l < "$work/err")" -eq 40
echo 'Verified twelve claims, refused the false enum lemma and confirmed the 40 open hex obligations.'
