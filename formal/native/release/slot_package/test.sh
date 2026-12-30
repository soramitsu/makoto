#!/bin/sh
# Exercise the receipt protocol with small synthetic observations. No Lean proofs are compiled here.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/slot-package.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    slots=$tmp/target/debug/slot_package
elif [ "$#" = 1 ]; then
    slots=$(CDPATH='' cd -- "$(dirname "$1")" && pwd -P)/$(basename "$1")
else
    exit 2
fi
cd "$tmp"
reject() {
    if "$slots" "$@" >partial 2>err || [ -s partial ]; then
        echo "accepted or emitted partial evidence for $*" >&2
        exit 1
    fi
    grep -q 'invalid saved link-slot evidence' err
}
invalid() {
    if sh "$here/../link_slot_memory_package.sh" "$@" >partial 2>err; then
        echo "accepted invalid arguments $*" >&2
        exit 1
    else
        [ "$?" = 2 ] && [ ! -s partial ] && grep -q '^usage:' err || exit 1
    fi
}
invalid
invalid --loans-only IMAGE CORE GUARDS OUT
invalid --compressors-only --loans-only IMAGE CORE GUARDS OUT
invalid --compressors-only IMAGE DIRECT OUT
invalid --loans-only IMAGE GUARDS OUT --progress DIR
invalid --compressors-only IMAGE CORE DIRECT OUT --release REPORT
invalid --loans-only --require-complete IMAGE GUARDS OUT
invalid --unknown IMAGE CORE GUARDS OUT
hash() {
    if command -v sha256sum >/dev/null 2>&1; then digest=$(sha256sum); else digest=$(shasum -a 256); fi
    printf '%s' "${digest%% *}"
}
mkdir -p archive verified/build verified/source guards/bodies out
ln -s "$(dirname "$here")" release
printf 'AAAABBBBCCCC' >image
identity=$(hash <image)
echo '{"fns":[{"name":{"module":"sha2","name":"compress"}},{"name":{"module":"sha512","name":"compress"}}]}' >core
echo '[[0,4,0,4],[1,8,4,4]]' >ranges
"$slots" compressor-jobs >"jobs"
[ "$(wc -l <"jobs")" -eq 2 ]
cp ranges full
for change in '.[0][2]=1' '.[1][3]=0' '.[1][0]=0' '.[0][1]=3' 'del(.[0])'; do
    jq "$change" full >ranges
    reject compressor-jobs
done
mv full ranges

# The generation directory must be a single sibling path component.
jq -n --arg image "$identity" '{image_sha256:$image, proof_directory:"proofs-7"}' >archive/guards.json
[ "$("$slots" archive)" = proofs-7 ]
cp archive/guards.json valid
for change in '.image_sha256="other"' '.proof_directory="../proofs-1"' '.proof_directory="proofs-1/child"'; do
    jq "$change" valid >archive/guards.json
    reject archive
done
mv valid archive/guards.json

# Compare the exact library, canonical Core, Ofuda and completed report.
cp image verified/build/library.dylib
jq -cj . core >verified/source/norito.core
echo '{"summary":{"open":0,"assumed":0,"proved":3,"total":3}}' >verified/source/norito.ofuda
canon=$({ printf 'makoto.core.v1\0'; cat verified/source/norito.core; } | hash)
cert=$({ printf 'makoto.ofuda.v1\0'; cat verified/source/norito.ofuda; } | hash)
jq -n --arg core "sha256:$canon" --arg cert "sha256:$cert" --arg image "$identity" \
   '{image_sha256:$image, canonical_core:$core, source_certificate:$cert}' >verified/build/build.json
jq -n --slurpfile cert verified/source/norito.ofuda --slurpfile build verified/build/build.json \
   '{build:$build[0],native_a2:$build[0],source_obligations:$cert[0].summary,all_core_entries_checked:true}' >release-report
[ "$("$slots" release-directory)" = . ]
"$slots" release >binding
jq -e '.source_obligations.proved==3' binding >/dev/null
cp release-report valid
for change in '.all_core_entries_checked=false' '.source_obligations.assumed=1' '.source_obligations.open=1' \
              '.build.image_sha256="other"' '.native_a2.source_certificate="other"'; do
    jq "$change" valid >release-report
    reject release
done
mv valid release-report
echo >>core
reject release
jq -c . verified/source/norito.core >core

# Build a tiny observation of each of the eight guard families.
echo 'guard model' >guards/bodies/PackageGuardBodies.lean
guard=$(hash <guards/bodies/PackageGuardBodies.lean)
jq -r '.[]|map(.//"-")|join(" ")' release/guard_bodies/groups.json >groups
while read -r kind _ receipt file key _; do
    mkdir "guards/$kind"
    report=guards/$kind/$receipt
    if [ "$kind" = update ]; then
        jq -n --arg id "$identity" '{image_sha256:$id,updates:[{routine:"step"}],sites:[{caller:"step"}]}' >"$report"
    else
        case "$kind" in
            frame|units|sha_fixtures) line='theorem safe1 : w.all (fun r => fits 16 r && misses 8 r)' ;;
            *) line='theorem safe_1 : w.all (safe 32 8 (-8))' ;;
        esac
        echo "$line" >"guards/$kind/$file"
        jq -n --arg id "$identity" --arg key "$key" --arg proof "$(hash <"guards/$kind/$file")" \
           '{image_sha256:$id,($key):$proof,entries:[{}]}' >"$report"
    fi
    echo "$kind $(hash <"$report")"
done <groups >hashes
jq -Rn --arg id "$identity" --arg proof "$guard" \
   '{image_sha256:$id,source_sha256:$proof,entries:[{name:"step",group:"update",start:4,save:4,check:12}],
     group_reports_sha256:([inputs|split(" ")|{(.[0]):.[1]}]|add)}' <hashes >guards/bodies/package-guards.json
"$slots" loans >observations
jq -e 'length==8 and .[0].windows==[["w",16]] and .[5].scope=="GroupUpdate4"' observations >/dev/null
printf '%s\n' '{"source":"fixture","claims":"c1\nc2\n"}' >generated
printf fixture >out/SavedLinkBodyLoans.lean
"$slots" loans-result >receipt
[ "$(head -n1 receipt)" = '1 2' ]
echo altered >>out/SavedLinkBodyLoans.lean
reject loans-result
echo altered >>guards/frame/frame-guards.json
reject loans

# Check each base, numbered checkpoint, proof source and state size.
jq -r '.[]|join(" ")' release/slot_package/models.json >models
while read -r model file; do cp "release/$file" "out/$model.lean"; done <models
echo control >out/ShaMutationBytes.lean
while read -r width offset count metadata; do
    tag=ShaSlot$width
    printf '%s' "$metadata" >"metadata-$width"
    dd if=image of="code-$width" bs=4 skip="$offset" count="$count" 2>/dev/null
    digest=$(hash <"code-$width")
    jq -n --argjson name "$metadata" --argjson width "$width" --arg tag "$tag" --arg hash "$digest" \
        '[($tag+"Base"),"base",[[($tag+"Part0"),"part"]],$tag,("import "+$tag+"Part0\n"),"control",
          {theorem:($tag+".preservesSpill"),machine_sha256:$hash,state_bytes:$width,start:$name.start,indirect_store_pcs:[]}]' >"packet-$width"
    printf base >"out/${tag}Base.lean"
    printf part >"out/${tag}Part0.lean"
    echo "import ${tag}Part0" >"out/$tag.lean"
    cp "packet-$width" packet
    [ "$("$slots" parts)" = 1 ]
    for change in '.[2]=[]' '.[2][0][0]="Part1"' '.[6].state_bytes=8' '.[6].start+=4' '.[6].machine_sha256="other"'; do
        jq "$change" "packet-$width" >packet
        reject parts
    done
done <"jobs"
"$slots" compressor-result >sha
[ "$(head -n1 sha)" = '2 SHA compressors' ]
echo changed >>out/ShaSlot32Part0.lean
reject compressor-result
printf part >out/ShaSlot32Part0.lean
mv out modules
mkdir out
mv modules out/compressor-physical
sed '1d' sha >out/compressor-physical/link-slot-sha.json

# Join all 19 reports. The argument and guard sets overlap at PC 8.
# PC 12 is deliberately absent from the first inventory.
printf _formatter >cache
echo '[[20,"00000000"],[24,"00000000"]]' >symbols
echo '{"release":true,"progress":true}' >flags
location() { jq -er --arg key "$1" '"out/"+.[$key]' "$here/reports.json"; }
report() {
    dest=$(location "$1")
    mkdir -p "$(dirname "$dest")"
    jq -n --arg image "$identity" --argjson record "$2" '{image_sha256:$image}+$record' >"$dest"
}
for file in direct-qualified/AllLinkedStackWords calls-complete/joint/AllCallLoans calls-complete/joint/SlotCallJoint \
            arguments-complete/ArgumentPhysicalStores arguments-complete/SlotArgumentStore arguments-complete/StoreEffects; do
    mkdir -p "out/${file%/*}"
    printf proof >"out/$file.lean"
done
proof=$(printf proof | hash)
report direct "{\"entries\":2,\"store_kinds\":{\"indirect\":2},\"instructions\":2,\"package_proof_sha256\":\"$proof\",
                \"routines\":[{\"start\":4,\"indirect_store_pcs\":[12,8],\"owns_saved_lr\":true}]}"
report loans "{\"guard_module_sha256\":\"$guard\"}"
report arguments "{\"routines\":[{\"writes\":[{\"pc\":8}]}],\"physical_stores\":{\"proof_sha256\":\"$proof\",
                   \"store_model_sha256\":\"$proof\",\"byte_model_sha256\":\"$proof\"}}"
report calls '{"call_sites":1,"checked_arguments":1,"unverified_fixed_arguments":[]}'
call_hash=$(hash <"$(location calls)")
report joint_calls "{\"arguments\":1,\"call_sites\":1,\"calls_with_multiple_loans\":0,\"proof_sha256\":\"$proof\",
                     \"model_sha256\":\"$proof\",\"source_receipt_sha256\":\"$call_hash\"}"
report crc_result '{"symbol":"_mk_crc64_xz_copy","function_words":1}'
report choices '{"additional_store_pcs":[]}'
report tags '{"entries":[]}'
for kind in header result frame literal crc; do report "$kind" '{"indirect_store_pcs":[]}'; done
for kind in copies prefixes arrays scalar; do report "$kind" '{"entries":{}}'; done
scalar_hash=$(hash <"$(location scalar)")
report scalar_physical "{\"proofs\":{},\"source_receipt_sha256\":\"$scalar_hash\"}"
mkdir out/physical-call-windows
jq -n --arg image "$identity" --arg core "$(hash <core)" '{image_sha256:$image,core_sha256:$core}' \
    >out/physical-call-windows/physical-call-loans.json
"$slots" summary >receipt
[ "$(head -n1 receipt)" = '2 1 1 1' ]
sed '1d' receipt >out/link-slot-isolation.json
jq -e '(.receipt_sha256|length)==19 and .routines[0].remaining==[12]
       and .group_static_store_pcs.guarded_body==1 and .verified_release.source_obligations.total==3' \
       out/link-slot-isolation.json >/dev/null
reject complete
report choices '{"additional_store_pcs":[12]}'
"$slots" summary >receipt
[ "$(head -n1 receipt)" = '2 2 0 0' ]
sed '1d' receipt >out/link-slot-isolation.json
"$slots" complete >/dev/null
jq '.unverified_fixed_abi_arguments=["open"]' out/link-slot-isolation.json >changed
mv changed out/link-slot-isolation.json
reject complete
report choices '{"additional_store_pcs":[99]}'
reject summary
report choices '{"additional_store_pcs":[12]}'
for file in "$(location calls)" out/compressor-physical/ShaSlot32Base.lean out/arguments-complete/StoreEffects.lean; do
    cp "$file" saved
    echo >>"$file"
    reject summary
    mv saved "$file"
done
report choices '{"additional_store_pcs":[],"core_sha256":"wrong"}'
reject summary
report choices '{"additional_store_pcs":[],"image_sha256":"wrong"}'
reject summary
echo 'Checked both compressor packets, eight guard groups, release binding and 19 report inputs'
