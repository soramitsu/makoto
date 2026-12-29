#!/bin/sh
set -eu

here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
temp=$(mktemp -d)
trap 'rm -rf "$temp"' EXIT
if [ "$#" = 0 ]; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$temp/"
    "${KAMOTSU:-kamotsu}" --package "$temp" build >&2
    bin=$temp/target/debug/writer_source
else
    bin=$1
fi

digest() {
    shasum -a 256 | cut -d ' ' -f 1
}

reject() {
    if "$bin" "$@" > "$temp/rejected" 2> "$temp/errors"; then
        echo 'Unexpected acceptance' >&2
        exit 1
    fi
    test ! -s "$temp/rejected"
}

# Restore Core ordinals independently of the selector. The result must
# keep the original clauses and field order, excluding observer rows.
jq -S '
  . as $saved |
  {advance:.advance,
   requests:[.jobs|to_entries[]|{name:.value.name,encoder:.key,payload:.value.payload}],
   core:{spec_fns:[.specs[]|{name:.}],types:[{Struct:{name:{module:"encoder",name:"Writer"},
         fields:[.writers[0][]|{name:.}]}}],fns:[]}} |
  .core.fns[.advance]={name:{module:"encoder",name:"advance"}} |
  reduce .requests[] as $r (.;
    .core.fns[$r.encoder]=($saved.jobs[$r.encoder] + {name:{module:"encoder",name:$r.name}}) |
    if $r.payload then .core.fns[$r.payload]={name:{module:"payload",name:$r.name}} else . end)
' "$here/calls.json" > "$temp/core"
"$bin" select "$temp/core" | jq -S . > "$temp/picked"
jq -S 'del(.jobs[].rows)' "$here/calls.json" > "$temp/expected"
cmp "$temp/expected" "$temp/picked"
for change in '.advance=0' '.requests[0].payload=114' '.requests[2].encoder=3' \
              '.core.fns[1].name.module="other"' '.core.types+=.core.types' \
              'del(.core.fns[0].ensures)' 'del(.core.fns[3].body)' '.core.spec_fns=[]|del(.core.types)'; do
    jq -S "$change" "$temp/core" > "$temp/change"
    reject select "$temp/change"
done

# The regenerated span proof may use a different directory. The three
# byte-slice String receipts must agree down to their last byte.
printf '%s' '{"string":false,"span":{"id":1},"nested":{"proof_directory":"span","id":1}}' > "$temp/file"
test "$("$bin" archive "$temp/file")" = true
jq '.nested.id=2' "$temp/file" > "$temp/change"
reject archive "$temp/change"
printf '%s' '{"string":true,"copies":["aa","bb","cc"],"published":["aa","bb","cc"]}' > "$temp/file"
test "$("$bin" archive "$temp/file")" = true
jq '.copies[1]+="0a"' "$temp/file" > "$temp/change"
reject archive "$temp/change"

jq -S '{
    entries:(.jobs|map({key:.name,value:{base:16,code:"01020304",controls:["control"],rows:.rows}})|from_entries),
    hashes:["p","s","c"],after:["p","s","c"],utf:20,target:24,theorem:"verified",control:"changed"
}' "$here/calls.json" > "$temp/observed"
"$bin" report-text "$temp/observed" | jq -e '.machine_words==1 and .discriminant_cases==24 and
    .callee==24 and .machine_sha256=="9f64a747e1b97f131fabb6b447296c9b6f0201e79fb3c5356e6c77e89b6a806a"' >/dev/null
"$bin" report-string "$temp/observed" | jq -e '.machine_words==1 and .discriminant_cases==48 and
    .native_callees=={"simdutf8::valid_utf8":20,"payload::put_span":24} and .span_receipt_sha256=="s"' >/dev/null
"$bin" report-span "$temp/observed" | jq -e --slurpfile saved "$here/calls.json" '
    .entries["encoder::write_field"].instruction_words==1 and .signed_control_sha256=="changed" and
    .observed_rows==($saved[0].jobs[0].rows+$saved[0].jobs[1].rows)' >/dev/null
for mode in span string; do
    jq '.after[0]="changed"' "$temp/observed" > "$temp/change"
    reject "report-$mode" "$temp/change"
done
for pair in text:write_text string:write_string span:write_field span:write_bytes; do
    # The field name is a jq variable.
    # shellcheck disable=SC2016
    for edit in 'del(.entries[$k].rows[0])' '.entries[$k].code="0102"' '.entries[$k].base=1'; do
        jq --arg k "${pair#*:}" "$edit" "$temp/observed" > "$temp/change"
        reject "report-${pair%:*}" "$temp/change"
    done
done

# Keep the signed rows separate from the interpreter under test. The
# fixtures pin all six original Lean modules, including the control proofs.
for kind in span text string; do
    case "$kind" in
        span)
            source=29a6b4ae511e3f7c5bd3db033b857d1fe187cb60f2e8a515a36f8e141417828d
            control=43045ed56165b3e1dec7945d097ae7673b29be96119945513959a9158deda189 ;;
        text)
            source=fa0e4d60bddfd583ac4f01b499e9be89872006dd34cfd086a8172fdce92383c7
            control=79b8d9572ee063f560f45e68bbab92a166ab88d8f20944266e83625ccf825ad9 ;;
        string)
            source=552ea39ebe1daa01af88d2e1263077b037ad3dca2b3ca9af8ccd053fefcd1314
            control=02afb0592c7cfc5d64d57657933a828dd00ba78d56c3dec93c37ca79bf178c76 ;;
    esac
    jq -S --arg kind "$kind" --slurpfile image "$here/../writer_trace/image.json" \
        --rawfile source "$here/../encoder_${kind}_result.lean.inc" \
        --rawfile control "$here/${kind}_control.lean.inc" --rawfile machine "$here/../encoder_span_machine.lean.inc" '
        .source = $source | .machine = $machine | .control = $control |
        .target = $image[0].field.target |
        if $kind == "span" then
          .jobs = [.jobs[0] + $image[0].field, .jobs[1] + $image[0].bytes]
        else .jobs |= map(select(.name == ("write_" + $kind))) end' "$here/calls.json" > "$temp/jobs"
    "$bin" modules "$temp/jobs" > "$temp/modules"
    test "$(jq -jr '.[0]' "$temp/modules" | digest)" = "$source"
    test "$(jq -jr '.[1]' "$temp/modules" | digest)" = "$control"
    if [ "$kind" = span ] && [ "${WRITER_CHECK_LEAN:-0}" = 1 ]; then
        # The instruction interpreter, its 48 table equalities and the four
        # negative controls are independent of the larger signed archive.
        {
            echo 'import Lean'
            jq -jr '.[0]' "$temp/modules" | sed -n '/^namespace Norito.Release.EncoderSpan$/p;/^def rows :/p;/^namespace Machine$/,/^end Machine$/p'
            echo 'end Norito.Release.EncoderSpan'
            echo 'namespace Norito.Release.EncoderSpanControl'
            jq -jr '.[1]' "$temp/modules" | sed -n '/^open EncoderSpan.Machine$/,$p'
            echo
        } > "$temp/WriterMachine.lean"
        (
            cd "$here/../../../lean"
            export LEAN_PATH="$temp:$PWD/.lake/build/lib/lean"
            lean -DwarningAsError=true -R "$temp" -o "$temp/WriterMachine.olean" "$temp/WriterMachine.lean"
            leanchecker WriterMachine
        )
    fi
    jq '.jobs[0].rows |= .[1:]' "$temp/jobs" > "$temp/change"
    reject modules "$temp/change"
done

jq -S '.jobs = [.jobs[0]]' "$here/calls.json" > "$temp/field"
test "$("$bin" call "$temp/field")" = true
jq '.jobs[0].ensures[0].prop.kind.Call[1][4].kind.Bool = false' "$temp/field" > "$temp/change"
test "$("$bin" call "$temp/change")" = false
for change in '.advance = 0' '.jobs[0].payload = 0' '.writers[0][3] = "pos"' '.specs[0].name = "other"' \
    '.jobs[0].ensures[0].prop.kind.Call[1][2].kind.View.kind.Old.kind.Local = 0' \
    '.jobs[0].body[1].kind.If.cond.Copy += 1' '.jobs[0].body[4].kind.Call.args[3].Shared.local = 0' \
    '.jobs[0].body[6].kind.Call.args[2].Value.Const.Bool = false'; do
    jq -S "$change" "$temp/field" > "$temp/change"
    reject call "$temp/change"
done

jq -nS '{image_sha256:"image",signed:{core:"c"}} as $base |
  {public:$base,span:($base + {theorem:"Norito.Release.SpanWriter.verified",start:16,
    machine_sha256:"h",byte_model_receipt_sha256:"p"}),
   callers:($base + {theorem:"Norito.Release.SpanCaller.verified",span_receipt_sha256:"s",
     replayed_span_directory:"span",entries:{write_field:{start:20,machine_sha256:"f"},
     write_bytes:{start:24,machine_sha256:"b"}}}),image:"image",signed:$base.signed,
   hashes:["p","s","c"],string:false,linked:{put_span:{pc:16,sha256:"h"},
      write_field:{pc:20,sha256:"f"},write_bytes:{pc:24,sha256:"b"}}}' > "$temp/deps"
"$bin" dependencies "$temp/deps" | jq -e '.theorem == "Norito.Release.EncoderSpan.verified"' >/dev/null
for change in '.callers.signed.core = "x"' '.hashes[1] = "x"' '.linked.write_field.pc = 16' '.linked.put_span.sha256 = "x"'; do
    jq -S "$change" "$temp/deps" > "$temp/change"
    reject dependencies "$temp/change"
done
echo 'Matched six signed writer modules and rejected changed calls and receipts'
