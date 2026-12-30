#!/bin/sh
# Synthetic programs keep the reader tests independent of the Arm archive.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    bin=$work/target/debug/sail_archive
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$work"
reject() {
    rc=0
    "$bin" "$@" >output 2>errors || rc=$?
    test "$rc" = 1 && test ! -s output || exit 1
}

"$bin" options --packet 'proof packet' --recordings=log.zip --reextract >args
jq -e '.packet=="proof packet" and .recordings=="log.zip" and .reextract' args >/dev/null
reject options --packet a --packet b
reject options --recordings log.zip
reject options --packet a --extra

mkdir -p 'packet/sub folder' repo
printf 'one\n' >'repo/a source'
digest() { shasum -a 256 "$1" | cut -d' ' -f1; }
jq -cn --arg id "$(digest 'repo/a source')" '{source_files:{"a source":$id}}' >packet/sources.json
printf 'a\000b\377' >'packet/sub folder/model'
(cd packet; shasum -a 256 sources.json 'sub folder/model') >packet/SHA256SUMS
"$bin" files packet repo >status
test "$(cat status)" = 'Matched 2 files and 1 source hashes.'
cp packet/SHA256SUMS original
for edit in '1d' '1p' 's@sub folder/@../@' 's@sub folder/@/@'; do
    sed "$edit" original >packet/SHA256SUMS
    reject files packet repo
done
cp original packet/SHA256SUMS
cp 'packet/sub folder/model' outside
printf 'c' >>'packet/sub folder/model'
reject files packet repo
rm 'packet/sub folder/model'
reject files packet repo
ln -s "$work/outside" 'packet/sub folder/model'
reject files packet repo
rm 'packet/sub folder/model'
cp outside 'packet/sub folder/model'
touch packet/extra
reject files packet repo
rm packet/extra
printf 'different\n' >'repo/a source'
reject files packet repo

jq -cn '{old_sha256:"d65d3d2747bfc627b2b20051b6383aa250cdf836fc1eda3b45113348c001fefa",
         recording:{binding:{source:"bound"},locations:{"40":25}}}' >record
jq -c '.recording.binding + {location_offsets:.recording.locations,
       controls:{rejected:[range(15)|tostring],
       synthetic:{renumbered:2694,static_cells:932,relocated_assertions:55}}}' record >helper
"$bin" helpers record helper >accepted
test "$(cat accepted)" = ok
for change in '.controls.rejected[3]="1"' '.controls.synthetic.renumbered+=1' \
              '.source="other"' '.location_offsets["40"] = 0'; do
    jq "$change" helper >bad
    reject helpers record bad
done
# A synthetic directory cannot satisfy the independent production pins.
reject generation packet
reject inputs packet
reject recordings packet repo
reject companion packet outside
echo 'Checked packet membership, source identities, helper bindings and production pin refusals.'
