#!/bin/sh
# Receipts and observed costs from independent SLEIGH, Z3 and SAT runs.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    bin=$dir/vector_evidence
    sh "$here/../../toolchain.sh" --ordinary "${MAKOTO_DRIVER:?set MAKOTO_DRIVER to the self-hosted package driver}" "$here" "$bin"
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
hash() {
    if command -v sha256sum >/dev/null; then sha256sum "$1" | cut -c1-64
    else shasum -a 256 "$1" | cut -c1-64
    fi
}
reject() {
    status=0
    "$bin" "$@" >partial 2>err || status=$?
    test "$status" = 1 && test ! -s partial || { echo "accepted $1 mutation" >&2; exit 1; }
}
cd "$dir"
for mode in masks report; do
    gzip -dc "$here/fixtures/$mode.json.gz" >"$mode"
done
gzip -dc "$here/fixtures/words.gz" >words
test "$(hash words)" = 834426253e31480d2a1396c9a069271b818fba6c34826d7f79f975911c6aa3bb

"$bin" plan >plan
"$bin" report report >checked
test "$(hash checked)" = d0172bad33a6c78dcd8b0b2efe0b518effd6591cc649262de25b97028bde04db
jq -e --slurpfile r checked '
  .regions == {"batch":422,"scalar":1527} and .v_set == $r[0].explicit_v_set and
  [.jobs[][3]] == ($r[0].certificates | keys_unsorted) and
  [.jobs[] | . as $j | range($j[1];$j[2]) | [$j[0],.]] ==
    ( [range(422) | ["batch",.]] + [range(1527) | ["scalar",.]] )' plan >/dev/null
for edit in '.[0][0]="other"' '.[0][1]="bad"' '.[0][2]="bad"' 'del(.[1][421])' \
            '.[1][0][2]=1' '.[1][422][2]=1' '.[1][422][1]=-1' \
            '.[1][0][0]=18446744073709551615' 'del(.[2][61])' '.[2]|=reverse' \
            '.[2][0]=.[2][1]' '.[2][3][1][0]|=ascii_upcase' '.[2][3][1][1]="a"' \
            '.[2][2][0]="batch-64-96"'; do
    jq -c "$edit" report >bad
    reject report bad
    grep -qx 'incomplete instruction evidence' err
done

"$bin" masks masks >decoded
test "$(hash decoded)" = 7d457cf199e90f3bb92a5c05d9d2d2a11079d961a13a6e09a772b36e0799330f
jq -e --slurpfile observations masks '
    .[0] == [$observations[0][1] | to_entries[] | select(.value[0][0]==205) | .key]' decoded >/dev/null
for edit in '.[1][258][1].Q=1' '.[1][260][1].Rd=20' '.[1][278][1].size=1' \
            '.[1][278][1].U=0' '.[0][260]="orr"' 'del(.[1][0])' \
            '.[1][111]=.[1][0]' '.[1][0]=.[1][111]' '.[1][0][0]=[18,83]' \
            '.[1][422]=.[1][278]'; do
    jq -c "$edit" masks >bad
    reject masks bad
done
jq -c '.[1][0][0]=[83,770] | .[1][1][0]=[485,487] | .[1][2][0]=[83,84,772]' masks >aliases
"$bin" masks aliases >out
jq -e '.[1].overlaps=={"(83, 770)":1,"(485, 487)":1,"(83, 84, 772)":1}' out >/dev/null

reject model words words
grep -qx 'unexpected Arm model' err
ln -s words link
reject model link words
grep -qx 'invalid Sail file' err
reject model words link
grep -qx 'invalid base' err
echo 'Checked 62 ordered receipts, 1,949 instruction results, 16 EXT sites and three V_set corrections.'
