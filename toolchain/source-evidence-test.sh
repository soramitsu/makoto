#!/bin/sh
# Start from a frozen source package and the independently recorded pin.
# There is no Ofuda, evidence directory or receipt template on this path.
set -eu
derive=$1
driver=$2
issuer=$3
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
fixture=$here/maintainer/complete-replay
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-source-evidence.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
export LC_ALL=C
pkg=$work/package
pin=$fixture/source.binary
claims=$work/claims
wire=$work/wire
cp -R "$fixture/package" "$pkg"
"$driver" source "$pkg" > "$work/input"
"$derive" inventory-full "$work/input" > "$claims"
"$derive" source-binary-candidate-v1 "$pkg" > "$work/candidate"
cmp "$pin" "$work/candidate"
"$issuer" issue-v1 "$pin" "$claims" > "$wire"
[ "$(wc -l < "$wire")" -eq 14 ]
"$derive" source-evidence-v1 "$pkg" "$pin" "$wire" > "$work/count"
grep -Fxq '14 pinned source proofs independently replayed.' "$work/count"
for action in build build-checked; do
    "$derive" source-evidence-v1 "$pkg" "$pin" "$wire" "--$action" > "$work/emitted.c"
    "$driver" "$action" "$pkg" > "$work/plain.c"
    cmp "$work/plain.c" "$work/emitted.c"
    [ -s "$work/emitted.c" ]
done

reject() {
    rc=0
    "$@" > "$work/out" 2> "$work/err" || rc=$?
    [ "$rc" = 1 ] && [ ! -s "$work/out" ] || {
        printf 'Unexpected result %s for %s\n' "$rc" "$*" >&2
        exit 1
    }
}
# Early and late evidence failures must suppress code generation.
for edit in '1d' '$d' '1p' '1s/advance/changed/' 's/\[\[1\]\]/[[0]]/' \
    '1s/"base":"sha256:./"base":"sha256:X/' 's/"contextual"/"direct"/' 's/}$//'; do
    sed "$edit" "$wire" > "$work/bad"
    if cmp -s "$wire" "$work/bad"; then exit 1; fi
    reject "$derive" source-evidence-v1 "$pkg" "$pin" "$work/bad" --build
done
: > "$work/empty"
reject "$derive" source-evidence-v1 "$pkg" "$pin" "$work/empty" --build-checked
for edit in 's/14$/13/' 's/14$/014/' 's/sha256:./sha256:X/' 's/statements\/2/statements\/1/'; do
    sed "$edit" "$pin" > "$work/changed"
    if cmp -s "$pin" "$work/changed"; then exit 1; fi
    reject "$issuer" issue-v1 "$work/changed" "$claims"
    reject "$derive" source-evidence-v1 "$pkg" "$work/changed" "$wire" --build
done
cp "$claims" "$work/other"
printf 'x\000False\000' >> "$work/other"
reject "$issuer" issue-v1 "$pin" "$work/other"

# A comment changes the source log but leaves all 14 goals intact.
# Even when each new pin and stream is valid, the two cannot be crossed.
printf '\n# second source log\n' >> "$pkg/Kamotsu.toml"
reject "$derive" source-evidence-v1 "$pkg" "$pin" "$wire" --build
"$derive" source-binary-candidate-v1 "$pkg" > "$work/second"
if cmp -s "$pin" "$work/second"; then exit 1; fi
"$issuer" issue-v1 "$work/second" "$claims" > "$work/other-wire"
reject "$derive" source-evidence-v1 "$pkg" "$work/second" "$wire" --build
"$derive" source-evidence-v1 "$pkg" "$work/second" "$work/other-wire" > "$work/again"
cmp "$work/count" "$work/again"
cp "$fixture/package/Kamotsu.toml" "$pkg/"
reject "$derive" source-evidence-v1 "$pkg" "$pin" "$work/other-wire" --build-checked
echo 'Verified 14 source proofs, both translations, evidence mutations and crossed source pins.'
