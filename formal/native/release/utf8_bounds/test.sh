#!/bin/sh
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
temp=$(mktemp -d)
finished=
trap 'rm -rf "$temp"; [ "$finished" = yes ] || exit 1' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$temp/"
    "${KAMOTSU:-kamotsu}" --package "$temp" build >&2
    bin=$temp/target/debug/utf8_bounds
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$temp"

emit() {
    case "$1" in
        vector) "$bin" vector "$2" "$here/../text_imports.lean.inc" \
            "$here/../utf8_progress.lean.inc" "$here/vector.lean.inc" ;;
        complete) "$bin" complete "$2" "$here/../utf8_progress_complete.lean.inc" "$here/complete.lean.inc" ;;
        scalar|words) "$bin" "$1" "$2" "$here/$1.lean.inc" ;;
        *) exit 1 ;;
    esac
}

check() {
    emit "$1" "$here/$1.json" > "$1"
    test "$(shasum -a 256 < "$1" | cut -d ' ' -f 1)" = "$2"
}

reject() {
    jq "$2" "$here/$1.json" > changed
    if emit "$1" changed >output 2>error || [ -s output ]; then
        echo "Accepted unexpected $1 change $2" >&2
        exit 1
    fi
    grep -qx 'invalid UTF-8 progress observations' error
}

check scalar fbef9be33976fe7938e4b8b0d270badba2ae3c5306c93362cb5078b343c3793c
check vector 6f3d3ae9ff9f66cc101fa854e86f45322d07924d00fd54c26679e1fedbf578ef
check words 33808e31ed9ad5bad0dd9a0ed37e0ac8cff8eae89f2bc9676af43ef948b5b5fa
check complete 72c0265f0b921ee28d68da3ad9fc99cdee2f9333b80d65520ee1c74d7053f210

# A scalar state cannot revisit itself. The dispatch and lead roots
# also reject unexpected returns and a continuation counter underflow.
for i in 0 7 84 127 131; do
    reject scalar ".code[$i] = 335544320"
done
for i in 0 84; do
    reject scalar ".code[$i] = 3596551104"
    reject scalar ".code[$i] = 4043310476"
done
reject scalar '.code[0] = 3506439234'
for i in 20 286 333; do
    reject words ".code[$i] = 335544320"
done

# Fast and empty entries must have a terminating credit graph, a
# positive decrement, a known import and in-body branch targets.
for op in 335544320 3506438210 2483027969 336068608; do
    for i in 118 261; do reject vector ".code[$i] = $op"; done
    for i in 178 15; do reject words ".code[$i] = $op"; done
done
for key in vector.start vector.scale vector.scalar_entry vector.tail_copy \
           vector.mutation.pc vector.mutation.original vector.mutation.mutant scalar.start; do
    reject complete ".$key += 1"
done
echo 'Matched 18 generated Lean modules and four reports. Rejected 29 instruction changes and eight stale report fields.'
# Exercise the ordered archive plan without compiling Lean or opening a
# historical release. Check digests against the actual projected sources.
digest() { shasum -a 256 | cut -d ' ' -f1; }
reject_archive() {
    if "$bin" archive "$@" >partial 2>error || [ -s partial ]; then
        echo 'Unexpected archive acceptance' >&2
        exit 1
    fi
}
printf 'linked fixture' >image
id=$(digest <image)
printf '{"phase":"vector","semantics":{"simdutf8::valid_utf8":7}}' >obs
"$bin" archive obs vector image "$here/../../Flow.lean" >public
jq -jr '.[0]' vector >expected
jq -e --arg id "$id" --arg proof "$(digest <expected)" '
   .filename=="utf8-progress.json" and .report.image_sha256==$id and .report.source_sha256==$proof and
   .report.body_semantics["simdutf8::valid_utf8"]==7 and ([.modules[][0]]==["Flow","Utf8Progress"])' public >/dev/null
jq -jer '.modules[1][1]' public >archived
cmp archived expected
scalar_model="$here/../utf8_progress_scalar.lean.inc"
printf '{"phase":"scalar"}' >obs
"$bin" archive obs scalar image "$scalar_model" >short
jq -e --arg id "$id" --arg model "$(digest <"$scalar_model")" '
   .report.image_sha256==$id and .report.model_sha256==$model and (.modules|length)==11 and
   (.report.certificate_modules_sha256|length)==9' short >/dev/null
for i in 1 2 3 4 5 6 7 8 9; do
    name=$(jq -er ".modules[$i][0]" short)
    jq -jr ".[$((i-1))]" scalar >part
    jq -jer ".modules[$i][1]" short >actual
    cmp part actual
    jq -e --arg k "$name.lean" --arg digest "$(digest <part)" '
        .report.certificate_modules_sha256[$k]==$digest' short >/dev/null
done
jq -cn --slurpfile vector public --slurpfile scalar short '
    {phase:"complete",vector:$vector[0].report,scalar:$scalar[0].report}' >obs
"$bin" archive obs complete image >joined
jq -e '.modules[0][0]=="Utf8Complete" and .filename=="utf8-complete.json"' joined >/dev/null
for edit in '.scalar.image_sha256="stale"' '.vector.image_sha256="stale"'; do
    jq "$edit" obs >damaged
    reject_archive damaged complete image
done
reject_archive obs scalar image
jq -cn --slurpfile public joined '
    {phase:"words",public:$public[0].report,reference:$public[0].report.start,semantics:{"simdutf8::utf8_words":17}}' >obs
dd if=/dev/zero of=body bs=4 count="$(jq -er '.[-1].words' words)" 2>/dev/null
model="$here/../utf8_words.lean.inc"
"$bin" archive obs words image "$model" body archived "$scalar_model" "$scalar_model" expected >scanner
jq -e --arg digest "$(digest <body)" '
    .filename=="utf8-words-progress.json" and .report.machine_sha256==$digest and
    .report.reachable_semantics_words==17 and (.modules|length)==7' scanner >/dev/null
reject_archive obs words image "$model" body archived "$model" "$scalar_model" expected
reject_archive obs words image "$model" body body "$scalar_model" "$scalar_model" expected
reject_archive obs words image "$model" expected archived "$scalar_model" "$scalar_model" expected
jq '.reference+=4' obs >damaged
reject_archive damaged words image "$model" body archived "$scalar_model" "$scalar_model" expected
printf '{"phase":"imports","semantics":{"text::copy":1}}' >obs
printf '["import Flow\\n",{"memory_sites":[],"internal_sites":[]}]' >calls
printf '{}' >core
"$bin" archive obs calls image core >text
jq -e --arg digest "$(digest <core)" '
   .modules[0][0]=="TextImportCandidate" and .report.core_structural_sha256==$digest and
   .report.scoped_text["text::copy"]==1 and (.report.hypotheses|length)==2' text >/dev/null
reject_archive obs calls image /dev/null
reject_archive obs calls image core core
echo 'Checked all five archive plans and nine rejections.'

if [ "${UTF8_BOUNDS_CHECK_LEAN:-0}" = 1 ]; then
    cp "$here/../../Flow.lean" Flow.lean
    cp "$here/../utf8_progress_scalar.lean.inc" Utf8ScalarModel.lean
    cp "$here/../utf8_words.lean.inc" WordsModel.lean
    jq -jr '.[0]' vector > Utf8Progress.lean
    jq -jr '.[0]' scalar > Utf8ScalarCode.lean
    for i in 0 1 2 3 4 5 6 7; do
        jq -jr ".[$((1+i))]" scalar > "Utf8ScalarRows$i.lean"
    done
    jq -jr '.[9]' scalar > Utf8ScalarProgress.lean
    jq -jr '.[0]' complete > Utf8Complete.lean
    jq -jr '.[0]' words > WordsImage.lean
    for i in 0 1 2 3; do
        jq -jr ".[$((1+i))]" words > "WordsTailRows$i.lean"
    done
    jq -jr '.[5]' words > WordsComplete.lean
    export LEAN_PATH=.
    for source in Flow.lean Utf8Progress.lean Utf8ScalarModel.lean Utf8ScalarCode.lean \
                  Utf8ScalarRows?.lean Utf8ScalarProgress.lean Utf8Complete.lean \
                  WordsModel.lean WordsImage.lean WordsTailRows?.lean WordsComplete.lean; do
        name=${source%.lean}
        lean -j1 -DwarningAsError=true -o "$name.olean" "$source"
        leanchecker "$name"
    done
fi
finished=yes
