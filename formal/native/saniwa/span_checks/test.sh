#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" -eq 0 ]; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    bin=$work/target/debug/span_checks
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$work"
refuse() {
    rc=0
    "$bin" "$@" >partial 2>error || rc=$?
    test "$rc" = 1 && test ! -s partial && test -s error || {
        echo "unexpected verdict for $*" >&2
        exit 1
    }
}
word() {
    printf %s "$2" | xxd -r -p | dd of="$1" bs=1 seek="$3" conv=notrunc 2>/dev/null
}
digest() {
    shasum -a 256 "$1" | cut -d' ' -f1
}
# The alternate prefix target lies behind the call site.
echo '{"write_field":[4096,0,64],"write_bytes":[4160,64,64],"put_span":[4224,128,472],"put_prefix":[4092,600,4]}' > table
dd if=/dev/zero of=image bs=604 count=1 2>/dev/null
word image 20000094 0
word image e10308aa 4
word image e2079f1a 60
word image e2179f1a 124
while read -r family id offset replacement; do
    "$bin" "$family" table image "$id" > packet
    head -1 packet > header
    tail -n +2 packet > data
    cp image expected
    word expected "$replacement" "$offset"
    cmp data expected
    if [ "$family" = callers ]; then
        jq -e --argjson i "$id" --arg hash "$(digest data)" '
            .last==($i==1) and .entry.instruction_words==16 and
            .entry.start==(4096+64*$i) and .change.address==(.entry.start+60)
            and .change.image_sha256==$hash' header >/dev/null
    else
        jq -e --argjson i "$id" --argjson off "$offset" '
            .last==($i==2) and .change.pc==(4096+$off)
            and .label==["callee","return cursor","cursor argument"][$i]' header >/dev/null
    fi
done <<'CASES'
callers 0 60 e2179f1a
callers 1 124 e2079f1a
transfer 0 0 ffffff97
transfer 1 596 8102128b
transfer 2 4 e10309aa
CASES
refuse callers table image 2
refuse transfer table image 3
cp image bad
word bad 00000000 60
refuse callers table bad 0
word bad 20000094 8
refuse transfer table bad 0
jq '.put_span[2]=468' table > short
refuse transfer short image 1
jq '.put_prefix[0]=134221824' table > far
refuse transfer far image 0
echo '{"evidence":{"encoder::write_bytes":["one"],"encoder::write_field":{"two":true}},"extra":3}' > bundle
"$bin" exchange bundle > changed
jq -e '.evidence["encoder::write_bytes"]=={"two":true} and .evidence["encoder::write_field"]==["one"] and .extra==3' changed >/dev/null
jq '.evidence.extra=1' bundle > bad
refuse exchange bad
jq '.evidence["encoder::write_bytes"]=.evidence["encoder::write_field"]' bundle > bad
refuse exchange bad
jq -n '(.fns[0].name={module:"encoder",name:"advance"}) |
    .fns[0].body[0].kind.Switch.arms[1].body[0].kind.Assign.src.Const.Bool=true' > core
"$bin" source core 0 > changed
jq -e '.fns[0].body[0].kind.Switch.arms[1].body[0].kind.Assign.src.Const.Bool==false' changed >/dev/null
refuse source changed 0
refuse source core 1
echo '{"write_bytes":"B","write_field":"F"}' > goals
"$bin" proof goals > source
grep -Fxq 'theorem write_field : ¬(F) := by' source
grep -Fxq 'theorem write_bytes : ¬(B) := by' source
refuse proof core
echo 'Matched two CSET changes, three transfer edits, a changed source, exchanged objects and two Lean declarations.'

# Keep the archive gate separate from the immutable external verifier.
# These files stand for bytes, never for accepted source or proof objects.
for file in public machine lean module writer core bundle; do
    printf '%s' "$file" > "$file"
done
jq -n --arg image "$(digest machine)" --arg source "$(digest lean)" --arg module_hash "$(digest module)" \
    --arg pub "$(digest public)" --arg core "$(digest core)" --arg bundle "$(digest bundle)" '
    {start:8, machine_sha256:$image, instruction_words:1} as $entry |
    {"encoder::write_field":$entry, "encoder::write_bytes":($entry + {start:12})} as $entries |
    {ofuda:"cert"} as $signed |
    {public:{signed:$signed,image_sha256:$image},signed:$signed,
     writer:{entries:$entries,observed_rows:[3,4],signed:$signed,image_sha256:$image,
        public_receipt_sha256:$pub,instruction_theorem:"Norito.Release.EncoderSpan.executed",
        compiled_modules:{EncoderSpan:{source_sha256:$source,object_sha256:$module_hash}}},
     controls:{entries:$entries,observed_rows:[3,4],changed_native:{},
        counterexamples_sha256:"proof",changed_source:"advance",swapped_object_control:"W0103"},
     start:8,callee:($entry + {entry:"payload::put_span",signed:$signed,image_sha256:$image,
        theorem:"Norito.Release.SpanWriter.verified",prefix_cases:11,typed_path_instruction_words:92}),
     replay:{entries:($entries|keys),source_certificate:"cert",bundle_sha256:$bundle,
        image_sha256:$image,core_sha256:$core},proof_directory:"test",domain:"test",
     compiled_modules:{},bridge_sha256:"digest",changed_image:{},swapped_objects:"W0103"}' > archive
"$bin" bind archive public machine lean module > /dev/null
"$bin" replay archive > /dev/null
"$bin" receipt archive writer > result
jq -e --arg h "$(digest writer)" '.instruction_receipt_sha256==$h and .observed_rows==[3,4]' result >/dev/null
"$bin" callee archive machine machine > /dev/null
"$bin" objects archive core > /dev/null
"$bin" summary archive bundle public writer > result
jq -e --arg h "$(digest writer)" '.callee.receipt_sha256==$h and .callee.checked_words==92 and
    .kernel_counterexamples==["wrongHeapAndCursor","exchangedMode"]' result >/dev/null
refuse bind archive writer machine lean module
refuse bind archive public machine module lean
refuse bind archive public writer lean module
refuse callee archive machine core
refuse objects archive public
refuse summary archive public public writer
for change in '.writer.entries["encoder::write_field"].start+=4' '.controls.observed_rows|=reverse' \
    '.replay.entries[1]=.replay.entries[0]' '.replay.source_certificate="changed"'; do
    jq "$change" archive > bad
    refuse receipt bad writer
done
echo 'Checked both span receipts and refused ten archive and identity changes.'
