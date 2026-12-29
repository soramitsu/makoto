#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
temp=$(mktemp -d)
trap 'rm -rf "$temp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$temp/"
    "${KAMOTSU:-kamotsu}" --package "$temp" build >&2
    bin=$temp/target/debug/utf8_paths
else
    bin=$1
fi

digest() {
    shasum -a 256 < "$1" | cut -d ' ' -f 1
}
reject() {
    if "$bin" "$@" > "$temp/out" 2> "$temp/error" || [ -s "$temp/out" ]; then
        echo 'Unexpected UTF-8 acceptance' >&2
        exit 1
    fi
    grep -Fxq 'invalid UTF-8 result check' "$temp/error"
}

"$bin" validators "$here/validators.json" > "$temp/check"
jq -e '. == {"simdutf8::valid_utf8":7,"payload::valid_utf8":2}' "$temp/check" > /dev/null
for change in '.functions[0].public=false' '.functions[1].ret="Word"' 'del(.functions[1])' \
              '.specs[39].name="scan"' '.functions[1].ensures[-1].origin="Inline"' \
              '.functions[0].ensures[-1].prop.kind.Binary[2].kind.Call[1][1].kind.Lift.kind.Local=2'; do
    jq "$change" "$here/validators.json" > "$temp/bad"
    reject validators "$temp/bad"
done
xxd -r -p "$here/words.hex" > "$temp/body"
test "$(digest "$temp/body")" = 2ec0fc812763a2d629e05aefe9896ef29d592be1187cfd13b8e7d28466b89b7c
"$bin" words "$here/words.json" "$temp/body" > "$temp/check"
jq -e '. == [["initial history","inclusive start bound"],
    [["empty return",56,1384120320],["rejected return",1308,1384120352],
     ["nonempty skip branch",52,1409291393],["ordered range check",36,1409286530]]]' "$temp/check" > /dev/null
for change in '.requires[0].prop.kind.Binary[1].kind.Binary[0]="Lt"' '.ensures=[]' \
              '.specs[34].name="accepts"' '.requires+=.requires' \
              '.ensures[0].prop.kind.Binary[2].kind.Binary[2].kind.Call[1][3].kind.Int="1"' \
              '.ensures[0].prop.kind.Binary[1].kind.Binary[2].kind.Binary[1].kind.Lift.kind.Local=1'; do
    jq "$change" "$here/words.json" > "$temp/bad"
    reject words "$temp/bad" "$temp/body"
done
head -c 1311 "$temp/body" > "$temp/bad"
reject words "$here/words.json" "$temp/bad"

# Recompute both assignment immediates and the 17 word edits from
# independently observed instructions. Keep the two source proofs apart.
xxd -r -p "$here/assign.hex" > "$temp/code"
test "$(digest "$temp/code")" = 40b2e24fa685ee81a449d633dba7a4f11c449e1fc982573eb8c9740eab92c894
printf '%s' '{"words":40,"shift":16,"used":65536,"signed":"original","altered":"lowered"}' > "$temp/meta"
printf '%s' 'SIGNED_POST MACHINE_SHIFT MACHINE_OFFSET' > "$temp/proof"
printf '%s' 'control SIGNED_POST' > "$temp/test"
"$bin" assign "$temp/meta" "$temp/code" "$temp/proof" "$temp/test" > "$temp/result"
jq -e '.[0]=="original 16 65536" and .[1]=="control lowered" and (.[2]|length)==17' "$temp/result" >/dev/null
jq -cj '.[2]' "$temp/result" > "$temp/edits"
test "$(digest "$temp/edits")" = 97bc4d76411db4cff62e911f8fa4ddea16e36a287d86e9c785afd2f7393180d3
for change in '.shift=15' '.used=65535' '.words=39' '.altered=.signed' 'del(.signed)'; do
    jq "$change" "$temp/meta" > "$temp/bad"
    reject assign "$temp/bad" "$temp/code" "$temp/proof" "$temp/test"
done
head -c 347 "$temp/code" > "$temp/bad"
reject assign "$temp/meta" "$temp/bad" "$temp/proof" "$temp/test"
for offset in 30 320; do
    cp "$temp/code" "$temp/bad"
    printf '\000' | dd of="$temp/bad" bs=1 seek="$offset" conv=notrunc 2>/dev/null
    reject assign "$temp/meta" "$temp/bad" "$temp/proof" "$temp/test"
done
reject assign "$temp/meta" "$temp/code" "$temp/test" "$temp/test"
printf '%s' ' SIGNED_POST' >> "$temp/test"
reject assign "$temp/meta" "$temp/code" "$temp/proof" "$temp/test"

# The paired controls replace a single mask inside the signed block
# declaration. A repeated literal in another definition is harmless.
cat > "$temp/defs" <<'LEAN'
def m_simdutf8.sf_block_ok (p w : Int) : Prop :=
  (16204198715729174752 : Int) = p ∧ (868082074056920076 : Int) = w

def other := (16204198715729174752 : Int)
LEAN
bind_definitions() {
    id=$({ printf 'makoto.definitions.v1\000'; cat "$1"; } | shasum -a 256 | cut -d ' ' -f1)
    printf '{"definitions":"sha256:%s"}' "$id" > "$temp/ofuda"
}
bind_definitions "$temp/defs"
"$bin" block "$temp/defs" "$temp/ofuda" > "$temp/controls"
grep -Fxq '  (16348879061405328098 : Int) = p ∧ (868082074056920076 : Int) = w' "$temp/controls"
grep -Fxq '  (16204198715729174752 : Int) = p ∧ (795741901218843403 : Int) = w' "$temp/controls"
grep -Fq 'sf_block_ok 32896 16140901064495857664' "$temp/controls"
grep -Fq 'sf_block_ok 8421520 17582052945254416384' "$temp/controls"
if grep -Fq 'def other' "$temp/controls"; then exit 1; fi
printf '\n' >> "$temp/defs"
reject block "$temp/defs" "$temp/ofuda"
for edit in 's/sf_block_ok/missing/' 's/16204198715729174752/0/' 's/868082074056920076/0/' \
            's/(16204198715729174752 : Int)/& + &/' 's/(868082074056920076 : Int)/& + &/'; do
    sed "$edit" "$temp/defs" > "$temp/wrong"
    bind_definitions "$temp/wrong"
    reject block "$temp/wrong" "$temp/ofuda"
done

# Preserve the distinct axiom audits for the scalar and reflected proofs.
"$bin" audit-result "$here/../utf8_result.lean.inc" "$here/../../core_axioms.lean.inc" > "$temp/proof"
test "$(digest "$temp/proof")" = ca0af49537b103fdc38539ee626ec7f45ad2520572ce0f3f4d0eba725e72bffe
"$bin" audit-word "$here/../utf8_fullword.lean.inc" "$here/../../core_axioms.lean.inc" > "$temp/proof"
test "$(digest "$temp/proof")" = 21c4413de6c6b6e444e279cc3a9eb624279dc1375777bc9cc27acba7435ab7e7
echo 'Matched signed mask edits and the two Lean axiom audits'

# Recreate raw observations of the independent instruction evaluator.
# The optional third column increments the final register byte.
awk '{ for(i=0;i<$1;i++) if (NF==2) print $2; else printf "%s%02x\n",$2,$3+i }' \
    "$here/observations.txt" | xxd -r -p > "$temp/rows"
test "$(digest "$temp/rows")" = 7dad02edcf51348fb0273a4a4ede65bb7e9500583e1a5096d4476e0916020eea
"$bin" samples > "$temp/samples"
test "$(digest "$temp/samples")" = 535dbee1974ce89433b4213439d5240bf00490f6d0cf2c26a13db8e79234b148
"$bin" rows "$temp/rows" > "$temp/tables"
test "$(digest "$temp/tables")" = b87e4368c947d92036a4cde58c7dff0a429b550a9d072a7a193a0a51b880c96f

edit() {
    cp "$temp/rows" "$temp/bad"
    printf '%s' "$2" | xxd -r -p | dd of="$temp/bad" bs=1 seek="$1" conv=notrunc 2>/dev/null
}
# Cursor and remaining count, loop exit, count-dependent classification.
for mutation in 50:00 51:01 45874:00 45875:01 45872:f403 46896:1804; do
    edit "${mutation%:*}" "${mutation#*:}"
    reject rows "$temp/bad"
done
# A different second-byte classification must change the emitted Lean table.
edit 19248 1804
"$bin" rows "$temp/bad" > "$temp/altered"
test "$(digest "$temp/altered")" = daa8bb24a324128b7bd9254927275afacbf17032a60b9a322434efce3b94ba9d
echo 'Matched both public contracts, private controls and 17,664 scalar observations'
# The observed Core word has 86 assignments before constructing any
# reference lanes. Its generated Lean module includes the axiom audit.
audit="$here/../../core_axioms.lean.inc"
"$bin" lanes "$here/lanes.json" "$audit" > "$temp/Utf8SourceBlock.lean"
test "$(digest "$temp/Utf8SourceBlock.lean")" = 3142407cfe5a9d742d298cbb74093a486696c6a2052da828c7817595418144e9
for change in '.current="a1"' '.previous="a0"' '.binders=""' '.lines[3][0]="v2"' \
              '.lines[3][2]=.lines[1][2] | .lines[3][1]=64' '.returns="v1"' '.returns="v200"' \
              '.unfinished="v85"' '.result="v84"' '.result="missing"' 'del(.lines[-1])'; do
    jq -c "$change" "$here/lanes.json" > "$temp/edited"
    reject lanes "$temp/edited" "$audit"
done
: > "$temp/empty"
reject lanes "$here/lanes.json" "$temp/empty"
reject lanes "$here/lanes.json" "$audit" "$temp/empty"
echo 'Matched the signed Core lane theorem and refused 13 invalid requests'

# Collect every public proof source in the exact replay order. Independently
# compare the scalar rows and the only module using reflected reduction.
"$bin" modules "$temp/rows" "$here/.." > "$temp/modules"
jq -e '[.[][0]] == ["Utf8ScalarRows","Utf8Result","Utf8Pack","Utf8FullWord",
       "Utf8ScanBytes","Utf8Scan","Utf8WalkSource","Utf8Vector","Utf8Dispatch","Utf8Complete"]' \
       "$temp/modules" >/dev/null
jq -jer '.[0][1]' "$temp/modules" > "$temp/actual"
cmp "$temp/actual" "$temp/tables"
jq -jer '.[3][1]' "$temp/modules" > "$temp/actual"
cmp "$temp/actual" "$temp/proof"
reject modules "$temp/bad" "$temp"

# Apply every emitted change against its actual original instruction.
jq -c '.[]' "$temp/edits" > "$temp/changes"
while read -r change; do
    printf '%s' "$change" > "$temp/request"
    "$bin" edit "$temp/code" "$temp/request" > "$temp/actual"
    if cmp -s "$temp/code" "$temp/actual"; then exit 1; fi
    jq -c '[.[0],.[2],.[1]]' "$temp/request" > "$temp/inverse"
    "$bin" edit "$temp/actual" "$temp/inverse" > "$temp/restored"
    cmp "$temp/restored" "$temp/code"
done < "$temp/changes"
for request in '[1,null,1]' '[348,null,0]' '[0,null,4294967296]' '[16,0,5]'; do
    printf '%s' "$request" > "$temp/request"
    reject edit "$temp/code" "$temp/request"
done

# The small binding below exercises archive and postcondition linkage.
# Full signed replay also runs the independent interpreters and Lean.
printf 'image' > "$temp/image"
printf 'core' > "$temp/core"
jq -cn --arg core "$(digest "$temp/core")" '
    {mode:"block",signed:{checked_core_sha256:$core,signed_core_sha256:("1"*64)}}' > "$temp/bind"
"$bin" receipt "$temp/bind" "$temp/image" "$temp/core" "$temp/defs" "$temp/tables" \
    "$temp/meta" "$temp/result" "$temp/proof" "$temp/controls" > "$temp/block"
jq -e --arg id "$(digest "$temp/defs")" '.definitions_sha256==$id' "$temp/block" >/dev/null
reject receipt "$temp/bind" "$temp/image" "$temp/code" "$temp/defs" "$temp/tables" \
    "$temp/meta" "$temp/result" "$temp/proof" "$temp/controls"
bind_definitions "$temp/defs"
jq '.obligations=[{class:"postcondition",id:"simdutf8::valid_utf8#1"},
    {class:"postcondition",id:"payload::valid_utf8#2"},{class:"other",id:"simdutf8::valid_utf8#3"}]' \
    "$temp/ofuda" > "$temp/receipt"
jq -nc --slurpfile block "$temp/block" --slurpfile modules "$temp/modules" '
   ([$modules[0][][0],"audit.Norito.Utf8Machine","MakotoPkg.Defs"] |
      map({key:.,value:("1"*64)})|from_entries) as $m |
   {mode:"public",block:$block[0],signed:$block[0].source,modules:$m,
    compiled_modules:($m|map_values({source_sha256:.})),stale_module_control:"Utf8ScalarRows",
    public_entries:["simdutf8::valid_utf8","payload::valid_utf8"],native_mutations_rejected:25,
    code_sha256:{},checked_entries:{"simdutf8::utf8_words":176},
    proof_directory:"proofs-abc",validator_axioms:"fixture",eight_byte_assembly:{}}' > "$temp/public"
"$bin" receipt "$temp/public" "$temp/image" "$temp/core" "$temp/defs" "$temp/receipt" > "$temp/validator"
jq -e '.postconditions["simdutf8::valid_utf8"]==["simdutf8::valid_utf8#1"] and
       .postconditions["payload::valid_utf8"]==["payload::valid_utf8#2"]' "$temp/validator" >/dev/null
for edit in '.block.source={}' '.block.image_sha256=""' '.modules.Utf8Result="bad"' \
            'del(.compiled_modules.Utf8Complete)' '.public_entries[0]=.public_entries[1]'; do
    jq "$edit" "$temp/public" > "$temp/changed"
    reject receipt "$temp/changed" "$temp/image" "$temp/core" "$temp/defs" "$temp/receipt"
done
jq 'del(.obligations[1])' "$temp/receipt" > "$temp/changed"
reject receipt "$temp/public" "$temp/image" "$temp/core" "$temp/defs" "$temp/changed"

jq -nc --slurpfile public "$temp/validator" '
    {mode:"words",signed:$public[0].signed,public_proof_directory:"proofs-abc",
     entry_address:4096,checked_instructions:176,rejected_mutations:[],rejected_source_mutations:[],code_sha256:{}}' > "$temp/private"
"$bin" receipt "$temp/private" "$temp/image" "$temp/core" "$temp/validator" "$temp/body" \
    "$temp/proof" "$temp/result" "$temp/controls" > "$temp/scan"
jq -e --arg id "$(digest "$temp/body")" '.machine_sha256==$id and .checked_instructions==176' "$temp/scan" >/dev/null
jq '.checked_instructions-=1' "$temp/private" > "$temp/changed"
reject receipt "$temp/changed" "$temp/image" "$temp/core" "$temp/validator" "$temp/body" \
    "$temp/proof" "$temp/result" "$temp/controls"
jq -nc --slurpfile public "$temp/validator" --slurpfile changes "$temp/edits" '
   {mode:"assign",signed:$public[0].signed,start:8192,validator:4096,proof_directory:"proofs-def",
    compiled_modules:{},stale_module_control:"SpanHeap",observed:{},reachable_words:40,
    native_controls:($changes[0]|map({pc:(8192+.[0]),original:.[1],replacement:.[2],reason:"fixture"}))}' > "$temp/assignment"
"$bin" receipt "$temp/assignment" "$temp/image" "$temp/core" "$temp/validator" "$temp/code" \
    "$temp/meta" "$temp/proof" "$temp/controls" "$temp/tables" > "$temp/assigned"
jq -e '.function_words==87 and (.native_controls|length)==17' "$temp/assigned" >/dev/null
for edit in 'del(.native_controls[0])' '.native_controls[2]=.native_controls[1]' \
            '.native_controls[1].original=0' '.signed.signed_core_sha256="stale"'; do
    jq "$edit" "$temp/assignment" > "$temp/changed"
    reject receipt "$temp/changed" "$temp/image" "$temp/core" "$temp/validator" "$temp/code" \
        "$temp/meta" "$temp/proof" "$temp/controls" "$temp/tables"
done
echo 'Checked ten ordered modules, 17 reversible word edits, four receipt types and 17 rejections.'
if [ "${UTF8_CHECK_LEAN:-0}" = 1 ]; then
    cd "$temp"
    # The generated table definitions refer only to Nat, Bool and List.
    sed '1s/^import MakotoPkg.Defs$/import Lean/' tables > Utf8ScalarRows.lean
    lean -j1 -DwarningAsError=true -o Utf8ScalarRows.olean Utf8ScalarRows.lean
    echo 'Lean accepted the standalone table definitions'
fi
