#!/bin/sh
# Fresh evidence for byte choice operations. This checks functional
# results and the declared recurrence, with no timing assumptions.
set -eu
derive=$1
driver=$2
issuer=$3
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
pkg=$here/source-pinned/subtle
pin=$here/source-pinned/subtle.pin
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-choice.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
export LC_ALL=C
reject() {
    code=0
    "$@" > "$work/out" 2> "$work/err" || code=$?
    if [ "$code" != 1 ] || [ -s "$work/out" ]; then
        printf 'Expected rejection without output for %s\n' "$*" >&2
        exit 1
    fi
}

wire=$work/proofs
"$derive" library-inventory-v1 "$pkg" "$pin" > "$work/claims"
[ "$(wc -c < "$work/claims")" -eq 121262 ]
"$issuer" issue-library-v1 "$pin" "$work/claims" > "$wire"
[ "$(wc -l < "$wire")" -eq 66 ]
[ "$(grep -Fc '"profile":"makoto-linear/4-library-choice/1"' "$wire")" -eq 66 ]
for tag in 1 2 3 4 5 6 7; do
    grep -Fq "\"projection\":$tag,\"proof\":{" "$wire"
done
for tag in 8 9 10 11 12; do
    grep -Fq "\"translation\":$tag,\"weights\":[[1]]}" "$wire"
done
"$derive" source-library-evidence-v1 "$pkg" "$pin" "$wire" > "$work/result"
printf '66 pinned library proofs independently replayed.\n' | cmp - "$work/result"
"$driver" lock "$pkg" > "$work/lock"
for mode in build build-checked; do
    "$derive" source-library-evidence-v1 "$pkg" "$pin" "$wire" "--$mode" > "$work/replayed.c"
    "$driver" "$mode-locked" "$pkg" "$work/lock" > "$work/plain.c"
    cmp "$work/replayed.c" "$work/plain.c"
    "${CC:-cc}" -std=c11 -Werror=return-type -DMAKOTO_TEST "$work/replayed.c" -o "$work/suite"
    "$work/suite"
done

for edit in 's/"projection":1,/"projection":01,/' 's/"projection":7,/"projection":12,/' \
    's/"translation":12,/"translation":7,/' 's/"translation":11,/"translation":13,/' \
    's/"translation":8,/"translation":0,/' '/"translation":12,/s/\[\[1\]\]/[[2]]/' \
    '1s/"id":"subtle/"id":"changed/2' 's|library-choice/1|library-record/2|' '66d'; do
    sed "$edit" "$wire" > "$work/changed"
    if cmp -s "$wire" "$work/changed"; then exit 1; fi
    reject "$derive" source-library-evidence-v1 "$pkg" "$pin" "$work/changed" --build
done

# The pinned source and statement digests for the edits below come from
# independently exported inventories. All three replacements preserve
# the obligation count. No source change can reuse the old base.
change() {
    mkdir "$work/$1"
    cp -R "$pkg/src" "$pkg/Kamotsu.toml" "$work/$1/"
    sed "$3" "$pkg/src/subtle$2.mkt" > "$work/$1/src/subtle$2.mkt"
    sed -n "s/^$1 //p" "$here/source-pinned/subtle-control-pins" > "$work/$1.pin"
}
change definition '.spec' 's/(a\[at + n - 1\] \^ b\[bt + n - 1\])/(a[at + n - 1] ^ a[at + n - 1])/'
reject "$derive" library-inventory-v1 "$work/definition" "$work/definition.pin"

# The changed constant gives exactly one false assertion. The original
# rule 12 and its exact singleton still fail after every identity, even
# those inside the 1..7 nested proofs, has been rebound.
change constant '' 's/Choice { value: nonzero \^ 1 }/Choice { value: nonzero ^ 0 }/'
"$derive" library-inventory-v1 "$work/constant" "$work/constant.pin" > "$work/false.claims"
reject "$issuer" issue-library-v1 "$work/constant.pin" "$work/false.claims"
grep -Fq 'Cannot produce witness for subtle::byte_equal#s6.postcondition.1' "$work/err"
sed '
s/"base":"sha256:[0-9a-f]*"/"base":"sha256:aa4ad8c4ff1c3e99911501dcdbde6ee5e4ec9325124fc5097dfa35a094e29d2d"/g
12s/"goal":"sha256:[0-9a-f]*"/"goal":"sha256:8a81333c7ae1537fdcbdde452e37e83858c64a548ef3f3c29d75dd70fd789ccd"/
' "$wire" > "$work/rebound"
reject "$derive" source-library-evidence-v1 "$work/constant" "$work/constant.pin" "$work/rebound" --build-checked

change selector '.spec' 's/example select_byte(17, 29, YES) == 29;/example select_byte(17, 29, YES) == 17;/'
"$derive" library-inventory-v1 "$work/selector" "$work/selector.pin" > "$work/false.claims"
reject "$issuer" issue-library-v1 "$work/selector.pin" "$work/false.claims"
grep -Fq 'Cannot produce witness for subtle::@example11#d.example.2' "$work/err"
sed '
s/"base":"sha256:[0-9a-f]*"/"base":"sha256:f537cc59c0c7b8964b4cdb11ee2d7849ce1db234f24684a2c53b7548dc006481"/g
63s/"goal":"sha256:[0-9a-f]*"/"goal":"sha256:fdd587ebfe8416e3152b19f84b4abe26ef705ada9c0916e6e8c1474a037eb638"/
64s/"goal":"sha256:[0-9a-f]*"/"goal":"sha256:a33064a6e99e696bb5cc7e38eecf6d301bb83259155c60dbed8c003814a4851d"/
' "$wire" > "$work/rebound"
reject "$derive" source-library-evidence-v1 "$work/selector" "$work/selector.pin" "$work/rebound"
echo 'Replayed 66 byte-choice receipts and rejected altered selectors, a changed recurrence and two rebound false statements.'
