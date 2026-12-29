#!/bin/sh
# Arrayvec exercise for authenticated v11 record projections, storage
# rules and closed data. Both source inventories match the S0 export.
set -eu
derive=$1
driver=$2
issuer=$3
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
pkg=$here/source-pinned/arrayvec
pin=$here/source-pinned/arrayvec.pin
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-storage.XXXXXXXX")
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
[ "$(wc -c < "$work/claims")" -eq 342265 ]
"$issuer" issue-library-v1 "$pin" "$work/claims" > "$wire"
[ "$(wc -l < "$wire")" -eq 96 ]
grep -Fq '"profile":"makoto-linear/4-library-record/1","proof":' "$wire"
for projection in scalar option; do
    grep -Fq "\"profile\":\"makoto-linear/4-library-record/2\",\"projection\":\"$projection\",\"proof\":" "$wire"
done
for rule in ground storage_ranges storage_traces; do
    grep -Fq "\"profile\":\"makoto-linear/4-library-record/2\",\"translation\":\"$rule\",\"weights\":[[1]]}" "$wire"
done
"$derive" source-library-evidence-v1 "$pkg" "$pin" "$wire" > "$work/result"
printf '96 pinned library proofs independently replayed.\n' | cmp - "$work/result"
"$driver" lock "$pkg" > "$work/lock"
for mode in build build-checked; do
    "$derive" source-library-evidence-v1 "$pkg" "$pin" "$wire" "--$mode" > "$work/replayed.c"
    "$driver" "$mode-locked" "$pkg" "$work/lock" > "$work/plain.c"
    cmp "$work/replayed.c" "$work/plain.c"
    "${CC:-cc}" -std=c11 -Werror=return-type -DMAKOTO_TEST "$work/replayed.c" -o "$work/suite"
    "$work/suite"
done

for edit in 's/"scalar"/"option"/' 's/"option"/"scalar"/' \
    's/"storage_ranges"/"storage_traces"/' 's/"storage_traces"/"storage_ranges"/' \
    '/"ground"/s/\[\[1\]\]/[[2]]/' '/"storage_ranges"/s/\[\[1\]\]/[[0]]/' \
    's|library-record/2|library-record/1|' '96d'; do
    sed "$edit" "$wire" > "$work/changed"
    if cmp -s "$wire" "$work/changed"; then exit 1; fi
    reject "$derive" source-library-evidence-v1 "$pkg" "$pin" "$work/changed" --build
done
sed 's@archive/11@archive/011@' "$pin" > "$work/bad"
reject "$issuer" issue-library-v1 "$work/bad" "$work/claims"
reject "$derive" library-inventory-v1 "$pkg" "$work/bad"

# Change the kept length from two to one. The independent S0 statement
# export changes only claim 71, a trace. Rebind its original affirmative
# singleton to the false assertion and update every base, including the
# bases of all nested proofs. Replay must still reject the trace.
mkdir "$work/false"
cp -R "$pkg/src" "$pkg/Kamotsu.toml" "$work/false/"
sed 's/kept == 2/kept == 1/' "$pkg/src/arrayvec.mkt" > "$work/false/src/arrayvec.mkt"
sed -n 's/^size //p' "$here/source-pinned/vector-control-pins" > "$work/false.pin"
"$derive" library-inventory-v1 "$work/false" "$work/false.pin" > "$work/false.claims"
reject "$issuer" issue-library-v1 "$work/false.pin" "$work/false.claims"
grep -Fq 'Cannot produce witness for arrayvec::capacity_and_initialized_prefix#s23.assert.1' "$work/err"
sed '
s/"base":"sha256:[0-9a-f]*"/"base":"sha256:ff79360a16891b7680b2c7a31b6bcd3cfb78f81bdbe5115bc0347124a6c78e0d"/g
71s/"goal":"sha256:[0-9a-f]*"/"goal":"sha256:7a9312a0b53c9e5426c3da778c845c9cd105ccfd35440babc990171a5a6da051"/
' "$wire" > "$work/rebound"
reject "$derive" source-library-evidence-v1 "$work/false" "$work/false.pin" "$work/rebound" --build-checked
echo 'Replayed 96 arrayvec receipts and rejected malformed profiles, changed proof rules and a rebound false trace.'

