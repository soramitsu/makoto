#!/bin/sh
# Rebuild all writer controls, one entry claim and both table kinds.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
# shellcheck source=/dev/null
. "$here/checks.sh"
bin=$1 reader=$2 writer=$3 entry=$4
cp prelude table-prelude
mkdir tables
cd tables
printf 'synthetic PE' >binary
{ printf 'makoto.artifact.v1\0'; cat binary; } >framed
jq -n --arg hash "$(sha framed)" '{mode:"program",arch:"x86_64",artifact:("sha256:"+$hash)}' >program
jq -n --rawfile prelude ../table-prelude --arg data "$(hex <binary)" \
  '{arch:"x86_64",batch:6,prelude:$prelude,scope:$prelude,binary:$data,frames:["first","last"],
    chunks:[[97,97,97,97,97,97],[97,97,97,97,97,97]],links:[[1,1,1],[]],size:2,start:0}' >base
jq '.mode="proof"|.name="ledger"|.image=.binary|.scenarios=[["entry","","⟨[65], 0, [], []⟩"]]' base >proof
"$entry" proof "$here/../entry_sources/PairSuffix.lean.in" >Ledger.lean
"$reader" program Ledger.lean >seen
cmp seen binary
for edit in 's/65/66/' 's/, 0,/, 1,/'; do
    sed "$edit" proof >bad
    "$entry" bad "$here/../entry_sources/PairSuffix.lean.in" >changed
    refuse "$bin" source Ledger.lean changed
done
sed '/^theorem entry/,$d' Ledger.lean >bad
refuse "$bin" source Ledger.lean bad
# The comparison proceeds in blocks of 256 bytes. Change the first and the
# last byte of each block, and drop or add a final byte.
for size in 1 255 256 257 512 513; do
    awk -v size="$size" 'BEGIN {for (i=0; i<size; i++) printf "a"}' >left
    test "$("$bin" source left left)" = ok
    for at in 0 255 256 511 512; do
        if [ "$at" -lt "$size" ]; then
            awk -v size="$size" -v at="$at" 'BEGIN {for (i=0; i<size; i++) printf "%s", (i==at ? "b" : "a")}' >right
            refuse "$bin" source left right
        fi
    done
    { cat left; printf a; } >right
    refuse "$bin" source left right
    refuse "$bin" source right left
done

for module in Mask Codec Ledger Fill Search Divrem Transfer; do
    name=$(printf %s "$module" | LC_ALL=C tr '[:upper:]' '[:lower:]')
    jq -cn --arg name "$name" --arg data "$(printf %s "$name" | hex)" '[$name,$data,[[65],[66]]]' >>images
    jq --arg name "$name" --arg data "$(printf %s "$name" | hex)" \
       '.name=$name|.binary=$data|.chunks=[[65],[66]]|.mode="mixed"' base >request
    "$writer" request >response
    jq -j '.[1]' response >"$module"Mixed.lean
    jq '.mode="output"' request >out
    "$writer" out >response
    jq -j '.[2]' response >"$module"Writes.lean
done
jq --slurpfile images images '.mode="generator"|.images=$images' base >request
"$writer" request >response
jq -j . response >WriterMain.lean
for edit in 'WriterMain:s/pe_mask/pe_codec/' 'MaskMixed:s/\.limit 1/.limit 0/' \
            'TransferWrites:s/\[65, 66\]/[66, 65]/'; do
    file="${edit%%:*}.lean"
    sed "${edit#*:}" "$file" >changed
    refuse "$bin" source "$file" changed
done

echo '{"mode":"responses","size":2,"start":0,"width":36}' >ranges
echo '{"mode":"frames","size":2}' >frames
jq '.size=3' frames >wrong-size
for module in Mask PairSecondAlloc; do
    if [ "$module" = Mask ]; then
        jq '.diagnostic=false|.module="Mask"' base >table
        result=MaskGraph.lean
        edit='.chunks=[[1]]'
    else
        jq '.diagnostic=true|.scope+="namespace PairSecondAlloc\n"|.module="PairSecondAlloc"|
          .title="pair_second_alloc_diagnostic"|.fields="input := [.byte 0, .byte 0], failAllocationAt := some 1"|
          .live=[4]|.message=("scratch_bytes allocation failed\n"|explode)' base >table
        result=PairSecondAllocResult.lean
        edit='.live=[]'
    fi
    data="$module"Data.lean
    part="$module"Part0.lean
    jq '.mode="data"' table >request
    "$writer" request >response
    jq -j . response >"$data"
    "$reader" program "$data" >seen
    cmp seen binary
    test "$("$reader" frames "$data")" = '["first","last"]'
    refuse "$reader" wrong-size "$data"
    jq "$edit" request >bad
    "$writer" bad >response
    jq -j . response >changed
    refuse "$bin" source "$data" changed
    jq '.mode="part"' table >request
    "$writer" request >response
    jq -j '.[0]' response >"$part"
    "$reader" ranges "$part" >rows
    # Compare the complete native recovery with the independently read
    # PE, frame and successor witnesses, including a split after row one.
    jq --arg module "$module" '.+{mode:"table",module:$module,size:2,width:36}' program >recover
    "$reader" recover . >combined
    jq -e --arg binary "$(hex <binary)" --slurpfile links rows \
        '.=={binary:$binary,frames:["first","last"],links:$links[0]}' combined >/dev/null
    for change in '.module="../Mask"' '.module=""' '.size=1' '.width=0' '.width=1' \
                  '.artifact="wrong"' '.arch="aarch64"'; do
        jq "$change" recover >bad
        refuse "$reader" bad .
    done
    mkdir -p split
    cp "$data" split/
    printf '%s\n' '(rows := [[1, 1, 1]])' >"split/$part"
    jq '.width=1' recover >split-request
    refuse "$reader" split-request split
    printf '%s\n' '(rows := [[]])' >"split/${module}Part1.lean"
    "$reader" split-request split >split-result
    cmp combined split-result
    printf '%s\n' '(rows := [[2]])' >"split/${module}Part1.lean"
    refuse "$reader" split-request split
    jq '{rows:.,frames:2,responses:3}' rows >counts
    test "$("$bin" responses counts)" = ok
    for edit in '.frames=3' '.responses=1' '.responses=true'; do
        jq "$edit" counts >bad
        refuse "$bin" responses bad
    done
    sed 's/\[1, 1, 1\]/[1, 2, 1]/' "$part" >bad
    refuse "$reader" ranges bad
    sed 's/start := 0/start := 1/' "$part" >changed
    refuse "$bin" source "$part" changed
    jq --slurpfile proof response '.mode="join"|.modules=[.module+"Part0"]|.names=$proof[0][1]' table >request
    "$writer" request >response
    jq -j . response >"$result"
    : >missing
    refuse "$bin" source "$result" missing
done
shasum -a 256 -c "$here/tables.sha256"
echo 'Reproduced the 22 original proof sources and rejected changed table rows and conclusions.'
