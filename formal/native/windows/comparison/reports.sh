#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
win=$(dirname "$here")
lean=$win/../../lean
# shellcheck source=/dev/null
. "$here/checks.sh"
bin=$1 reader=$2 fixture=$3 plans=$4 writer=$5
"$plans" --plan reader >reader-plan
"$plans" --plan writer >writer-plan
echo '{"mode":"archive"}' >archive
for arch in x86_64 aarch64; do
    mkdir -p "$arch/entries"
    cp cases.json module-names.json "$arch/"
    cp reader-plan "$arch/reader"
    cp writer-plan "$arch/writer"
    cd "$arch"
    printf %s "$arch" >machine
    jq -n --arg arch "$arch" --arg hash "$(sha machine)" \
        '{arch:$arch,repository:"soramitsu/makoto",run_id:"123",attempt:"2",commit:("a"*64),
          manifest_sha256:$hash}' >origin
    "$fixture" build entries "$win"
    "$fixture" modules entries >inventory
    test "$("$reader" inventory "$win" "$lean/audit/NativeProof/CoreJson.lean")" = ok
    for mode in unsigned signed; do
        "$bin" "$mode" entries/results.json >"$mode.json"
        # The source hashes depend on the checkout and are checked above.
        jq -cSj 'del(.source_sha256)' "$mode.json" >"../$arch-$mode"
    done
    jq '{arch:.architecture,entries,accepted:(.entries|map_values({artifact,ofuda,core,toolchain}))}' \
         signed.json >bound
    test "$("$bin" bindings bound)" = ok
    for field in core toolchain artifact ofuda; do
        jq --arg field "$field" '.entries.mask[$field]="changed"' bound >bad
        refuse "$bin" bindings bad
        grep -Fq mask error
    done
    cd ..
done
for mode in signed unsigned; do
    jq -s '{x86_64:.[0].provenance,aarch64:.[1].provenance}' "x86_64-$mode" "aarch64-$mode" >origins
    test "$("$bin" origins origins)" = ok
    if [ "$mode" = signed ]; then
        for edit in '.attempt="3"' '.run_id="124"' '.commit=("a"*40)' '.commit=("a"*63+"b")' \
                '.arch="x86_64"' '.manifest_sha256="x"' '.extra=true' '.repository="foreign"'; do
            jq ".aarch64|=($edit)" origins >bad
            refuse "$bin" origins bad
        done
        for arch in x86_64 aarch64; do
            jq --arg a "$arch" '.[$a]={unsigned:true}' origins >bad
            refuse "$bin" origins bad
        done
    fi
done

# Matching targets can be wrong in the same way. Test both simultaneous
# edits and one-sided edits against the separately declared fixtures.
cp x86_64/signed.json x86_64/entries/results.json
cp aarch64/signed.json aarch64/entries/results.json
"$fixture" pair >comparison
test "$("$reader" comparison)" = ok
# Bind both raw reports and the two checkout-derived model sets in a
# single invocation. Keep this fixture independent of the driver plan.
jq --slurpfile m module-names.json --slurpfile l x86_64/signed.json --slurpfile r aarch64/signed.json \
   '$m[0].entries.static as $names | .+{mode:"proofs",kind:"entries",block:8,left:$l[0],right:$r[0],
     model:$names[0:7],read_model:$names[7:14],read_cases:$names[14:20]}' comparison >paired
test "$("$reader" paired "$win" "$lean/audit/NativeProof/CoreJson.lean")" = ok
for edit in 'del(.left.source_sha256["PairReads.lean"])' '.right.source_sha256["PE.lean"]=("0"*64)' \
            '.left.entries.pair.obligations=11' '.read_cases=[]'; do
    jq "$edit" paired >bad
    refuse "$reader" bad "$win" "$lean/audit/NativeProof/CoreJson.lean"
done
for edit in '.entries.pair.exit_status=17' '.entries.workspace.exit_status=0' '.entries.octet.stdout_hex="00"' \
        '.entries.mask.exit_status=false' '.entries.octet.obligations=true' '.entries.ledger.reference_cases=true' \
        '.entries.pair.reference_cases=1' '.entries.pair.toolchain="other"' '.entries.mask.stdout_hex="6f6e65206c696e650a"' \
        '.mutations=false' '.read_theorems={}' '.stream_theorems={}' '.entries.pair.obligations=11' \
        'del(.entries.workspace)'; do
    jq "(.left,.right)|=($edit)" comparison >bad
    refuse "$reader" bad
done
for edit in '.right=.left' '.right.entries.pair.core=.left.entries.mask.core' '.right.entries.pair.stdout_hex="00"' \
        '.right.entries.pair.exit_status=17' '.right.entries.pair.obligations=11' '.right.entries.pair.reference_cases=9' \
        'del(.right.entries.workspace)' '.right.entries.pair.steps|=(.other=.second_read_error|del(.second_read_error))'; do
    jq "$edit" comparison >bad
    refuse "$reader" bad
done
for count in true false -1 1.5 0; do
    jq ".right.entries.octet.steps.entry=$count" comparison >bad
    refuse "$reader" bad
done
jq '.left.entries.octet.steps.entry="big"' comparison | sed 's/"big"/100000000000000000000000000/' >big
test "$("$reader" big)" = ok

"$bin" tape >statuses
test "$(sha statuses)" = 3939c501509adb7c121268d6fa0f5fe954397388d99b139f3fa12c2aa76df35e
echo '{"mode":"statuses"}' >request
test "$("$reader" request statuses)" = ok
dd if=statuses of=wrong bs=65792 count=1 2>/dev/null
refuse "$reader" request wrong
for offset in 0 65535 65536 65791 65792; do
    cp statuses wrong
    printf '\001' | dd of=wrong bs=1 seek="$offset" conv=notrunc 2>/dev/null
    refuse "$reader" request wrong
done

cd x86_64
proof=entries/PairContract.lean
mv "$proof" original
refuse "$reader" ../archive "$lean/lean-toolchain" entries
: >"$proof"
refuse "$reader" ../archive "$lean/lean-toolchain" entries
mv original "$proof"
mv entries/lean-toolchain pin
refuse "$reader" ../archive "$lean/lean-toolchain" entries
echo leanprover/lean4:nightly >entries/lean-toolchain
refuse "$reader" ../archive "$lean/lean-toolchain" entries
mv pin entries/lean-toolchain
for name in Bytes248 Pair Stream OutputTests PairContract; do
    file="entries/$name.lean"
    mv "$file" original
    if [ "$name" = PairContract ]; then
        : >"$file"
        jq --arg hash "$(sha "$file")" '.source_sha256["PairContract.lean"]=$hash' signed.json >entries/results.json
    else
        jq --arg key "$name.lean" 'del(.source_sha256[$key])' signed.json >entries/results.json
    fi
    # The archive is internally consistent. Its checkout inventory must
    # still reject the omission or the rehashed shared file.
    "$reader" ../archive "$lean/lean-toolchain" entries >packet
    "$fixture" modules entries >inventory
    refuse "$reader" inventory "$win" "$lean/audit/NativeProof/CoreJson.lean"
    grep -Fq "$name.lean" error
    mv original "$file"
done

# Rebuild the parent with the schedule fixture's exact output bytes.
rm -r entries
mkdir entries
"$fixture" build entries "$win"
for kind in writes diagnostics; do
    mkdir "$kind"
    "$fixture" build "$kind" "$win"
    "$fixture" modules "$kind" >inventory
    "$fixture" schedule "$kind" >request
    test "$("$reader" inventory "$win" "$lean/audit/NativeProof/CoreJson.lean")" = ok
    test "$("$reader" request)" = ok
    if [ "$kind" = writes ]; then core=writer; else core=reader; fi
    jq -n --arg kind "$kind" '{mode:"plan",kind:$kind}' >query
    "$writer" query >schedule
    jq --arg kind "$kind" --slurpfile config schedule --slurpfile projection "$core" \
        --slurpfile report "$kind/results.json" --slurpfile parent entries/results.json \
        '.+{mode:"proofs",kind:$kind,plan:$config[0],core:$projection[0],report:$report[0],parent:$parent[0]}' \
        request >joint
    test "$("$reader" joint "$win" "$lean/audit/NativeProof/CoreJson.lean")" = ok
    for edit in '.report.source_sha256={}' '.plan.part=37' '.digest="stale"' '.core.names=[]'; do
        jq "$edit" joint >bad
        refuse "$reader" bad "$win" "$lean/audit/NativeProof/CoreJson.lean"
    done
    if [ "$kind" = writes ]; then
        required='MaskPart36 CodecMixed TransferWrites LedgerGraph'
        module=WriteGenerator
        for edit in '.[-1][-1]+=1' '.[-1]=([.[-2][-1]]+.[-1])|.[-2]=.[-2][:-1]'; do
            jq ".report.entries.mask.chunks|=($edit)" request >bad
            refuse "$reader" bad
        done
    else
        required='PairAll OctetAll WorkspaceAll CorePrograms PairFirstAllocBytePipe PairSecondReadByteFatal PairSecondReadStablePart36 OctetReadPart36'
        module=HandleCalls
        for edit in 'del(.report.controls.pair_all)' 'del(.report.core_theorems.workspace)'; do
            jq "$edit" request >bad
            refuse "$reader" bad
        done
    fi
    for name in $required; do
        jq --arg key "$name.lean" 'del(.hashes[$key])' inventory >bad
        refuse "$reader" bad "$win" "$lean/audit/NativeProof/CoreJson.lean"
        grep -Fq "$name.lean" error
    done
    for name in "$module" Extra; do
        jq --arg key "$name.lean" '.hashes[$key]=("0"*64)' inventory >bad
        refuse "$reader" bad "$win" "$lean/audit/NativeProof/CoreJson.lean"
    done
    jq '.hashes={}' inventory >bad
    refuse "$reader" bad "$win" "$lean/audit/NativeProof/CoreJson.lean"
    for n in 36 100000000000000000000000000000000000000000000000000; do
        jq '.cases[(.cases|keys[0])]="frames"' inventory | sed "s/\"frames\"/$n/" >bad
        refuse "$reader" bad "$win" "$lean/audit/NativeProof/CoreJson.lean"
    done
    for edit in '.release_theorems={}' '.contract_theorems={}' '.report_sha256="different"' \
            '.architecture="aarch64"' '.entries={}'; do
        jq ".report|=($edit)" request >bad
        refuse "$reader" bad
    done
    jq -r '.report.entries|.[keys[0]]|keys[]' request >fields
    while read -r field; do
        jq --arg k "$field" '.report.entries|= (.[keys[0]][$k]=null)' request >bad
        refuse "$reader" bad
    done <fields
done
echo 'Checked both producer identities, entry reports, module sets, write boundaries and diagnostic schedules.'
