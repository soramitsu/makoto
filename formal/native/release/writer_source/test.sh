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
