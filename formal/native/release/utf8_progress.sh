#!/bin/sh
# Replay the linked Text and UTF-8 progress certificates. The machine
# interpreter, the proof generators and the archive checker are native.
# Compile their modules in dependency order and publish the report last.
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
export LC_ALL=C
usage() {
    echo 'usage: utf8_progress.sh [--mode vector|scalar|complete|imports] --image IMAGE --core CORE --out DIR'
    echo '       utf8_progress.sh --mode words --image IMAGE --core CORE --out DIR --utf8 PUBLIC [--vector DIR] [--scalar DIR]'
}
bad() { usage >&2; if [ "$#" != 0 ]; then echo "utf8_progress.sh: error: $1" >&2; fi; exit 2; }
fail() { echo "$1" >&2; exit 1; }
mode=vector image='' core='' out='' utf8='' vector='' scalar=''
while [ "$#" -gt 0 ]; do
    case "$1" in
        -h|--help) usage; exit 0 ;;
        --*=*) key=${1%%=*} value=${1#*=} ;;
        --*) [ "$#" -ge 2 ] || bad; key=$1 value=$2; shift ;;
        *) bad ;;
    esac
    [ -n "$value" ] || bad
    case "$key" in
        --mode) mode=$value ;;
        --image) image=$value ;;
        --core) core=$value ;;
        --out) out=$value ;;
        --utf8) utf8=$value ;;
        --vector) vector=$value ;;
        --scalar) scalar=$value ;;
        *) bad ;;
    esac
    shift
done
case "$mode" in vector|scalar|complete|words|imports) ;; *) bad ;; esac
[ -n "$image" ] && [ -n "$core" ] && [ -n "$out" ] || bad
if [ "$mode" = words ]; then
    [ -n "$utf8" ] || bad '--mode words requires --utf8'
elif [ -n "$utf8$vector$scalar" ]; then
    bad '--utf8, --vector and --scalar apply only to --mode words'
fi
native=$(CDPATH='' cd -- "$(dirname "$0")/.." && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/utf8-progress.XXXXXXXX")
# Bash 3.2, the macOS sh, leaves an unset variable or a syntax error with
# status 0 once an EXIT trap is set. Every run that stops early has status 1.
finished=
trap 'rm -rf "$work"; [ "$finished" = yes ] || exit 1' EXIT
trap 'exit 1' HUP INT TERM
work=$(CDPATH='' cd -- "$work" && pwd -P)
# shellcheck source=formal/native/release/literal_tools.sh
. "$native/release/literal_tools.sh"
cp -- "$image" "$work/image"
cp -- "$core" "$work/core"
directory() { mkdir -p -- "$1" && (CDPATH='' cd -- "$1" && pwd -P); }
MAKOTO_IMAGE_READER=${MAKOTO_IMAGE_READER:-$(literal_build image)}
MAKOTO_CORE_TABLES=${MAKOTO_CORE_TABLES:-$(literal_build core_tables)}
MAKOTO_UTF8_MACHINE=${MAKOTO_UTF8_MACHINE:-$(literal_build utf8_machine)}
bounds=${MAKOTO_UTF8_BOUNDS:-$(literal_build release/utf8_bounds)}
writer=${MAKOTO_CHECKED_REPLAY:-$(literal_build checked_replay)}
export MAKOTO_IMAGE_READER MAKOTO_CORE_TABLES MAKOTO_UTF8_MACHINE
reader=$MAKOTO_IMAGE_READER
machine=$MAKOTO_UTF8_MACHINE

# Report a checker's refusal without its partial output.
native_step() {
    file=$1
    shift
    "$@" >"$file"
    [ -s "$file" ] || fail 'empty checker result'
}

# Bind every routine to the entry table of the frozen image.
native_step "$work/index" "$reader" index "$work/image"
jq empty "$work/core"
out=$(directory "$out")
if [ "$mode" = words ]; then
    public=$(CDPATH='' cd -- "$utf8" && pwd -P)
    vector=$(CDPATH='' cd -- "${vector:-$public/vector}" && pwd -P)
    scalar=$(CDPATH='' cd -- "${scalar:-$public/scalar}" && pwd -P)
fi
# The scalar states never leave the routine, so they bind no import.
if [ "$mode" != scalar ]; then native_step "$work/links" "$reader" linkage "$work/image"; fi
native_step "$work/ranges" "$reader" ranges "$work/image" "$work/core"
jq -e '[.fns[].name|"\(.module)::\(.name)"]|length==(unique|length)' "$work/core" >/dev/null ||
    fail 'ambiguous release entry'
native_step "$work/entries" "$MAKOTO_CORE_TABLES" select "$work/core" "$release/utf8_bounds/selection.json" \
    "$work/ranges" "$work/image"
native_step "$work/scanner" "$MAKOTO_CORE_TABLES" select "$work/core" "$native/utf8_machine/selection.json" \
    "$work/ranges" "$work/image"

body() {
    range=$(jq -er --arg name "$1" --slurpfile ranges "$work/ranges" \
        '.ids[$name] as $id | $ranges[0][] | select(.[0]==$id) | "\(.[2]+1) \(.[3])"' "$work/entries")
    tail -c "+${range% *}" "$work/image" | head -c "${range#* }"
}
semantics() {
    native_step "$work/observed" sh "$native/utf8.sh" "$work/image" "$work/core" --release
}
prove() {
    label=$1
    shift
    native_step "$work/$label.packet" "$bounds" "$label" "$work/request" "$@" "$release/utf8_bounds/$label.lean.inc"
}
memcpy() {
    jq -er '[.imports[]|select(.[1]=="_memcpy")[0]]|if length==1 then .[0] else error("ambiguous memcpy import") end' \
        "$work/links"
}
observed() {
    target=$(memcpy)
    jq -cS --arg name "$1" --argjson memcpy "$target" '.entries[$name]+{memcpy:$memcpy}' "$work/entries"
}

vector_plan() {
    semantics
    observed simdutf8::valid_utf8 >"$work/request"
    prove vector "$release/text_imports.lean.inc" "$release/utf8_progress.lean.inc"
    jq -cS '{phase:"vector",semantics:.}' "$work/observed" >"$work/facts"
    native_step "$work/plan" "$bounds" archive "$work/facts" "$work/vector.packet" "$work/image" "$native/Flow.lean"
}
scalar_plan() {
    native_step "$work/witness" "$machine" scalar "$work/scanner"
    jq -cS --slurpfile witness "$work/witness" '.entries["simdutf8::valid_utf8"]
        | {base,code:.code[136:268],mutation:$witness[0]}' "$work/entries" >"$work/request"
    prove scalar
    printf '{"phase":"scalar"}' >"$work/facts"
    native_step "$work/plan" "$bounds" archive "$work/facts" "$work/scalar.packet" "$work/image" \
        "$release/utf8_progress_scalar.lean.inc"
}
complete_plan() {
    body simdutf8::valid_utf8 >"$work/body"
    tail -c +489 "$work/body" | head -c 28 >"$work/reduction"
    native_step "$work/high" "$machine" high "$work/reduction"
    observed simdutf8::valid_utf8 >"$work/public"
    jq -cn --slurpfile vector "$out/vector/utf8-progress.json" --slurpfile scalar "$out/scalar/utf8-scalar-progress.json" \
        '{phase:"complete",vector:$vector[0],scalar:$scalar[0]}' | jq -cS . >"$work/facts"
    jq -cS --slurpfile facts "$work/facts" --slurpfile entries "$work/entries" '
        $entries[0].entries["payload::valid_utf8"] as $wrapper
        | .+$facts[0]+{wrapper:$wrapper.base,payload:$wrapper.code}' "$work/public" >"$work/request"
    prove complete "$release/utf8_progress_complete.lean.inc"
    native_step "$work/plan" "$bounds" archive "$work/facts" "$work/complete.packet" "$work/image"
}
words_plan() {
    semantics
    observed simdutf8::valid_utf8 >"$work/request"
    prove vector "$release/text_imports.lean.inc" "$release/utf8_progress.lean.inc"
    jq -jr '.[0]' "$work/vector.packet" >"$work/regenerated"
    observed simdutf8::utf8_words >"$work/request"
    prove words
    body simdutf8::utf8_words >"$work/private"
    # Isolate the reduction from its unique LDP Q0, Q1, [X1] to the changed branch.
    window=$(jq -er --argjson pair "$((0xad400420))" --slurpfile packet "$work/words.packet" '
        [.code|to_entries[]|select(.value==$pair).key*4] as $load
        | ($packet[0][-1].mutation.pc-.base) as $stop
        | if ($load|length)==1 and $stop>$load[0] then "\($load[0]+1) \($stop-$load[0])"
          else error("ambiguous vector load") end' "$work/request")
    tail -c "+${window% *}" "$work/private" | head -c "${window#* }" >"$work/reduction"
    native_step "$work/high" "$machine" high-private "$work/reduction"
    jq -cS --slurpfile public "$public/utf8-complete.json" --slurpfile entries "$work/entries" '
        {phase:"words",semantics:.,public:$public[0],
         reference:$entries[0].entries["simdutf8::valid_utf8"].base}' "$work/observed" >"$work/facts"
    native_step "$work/plan" "$bounds" archive "$work/facts" "$work/words.packet" "$work/image" \
        "$release/utf8_words.lean.inc" "$work/private" "$vector/Utf8Progress.lean" \
        "$scalar/Utf8ScalarModel.lean" "$release/utf8_progress_scalar.lean.inc" "$work/regenerated"
}
# worker NAME FAMILY: replay one family, whose report is one JSON value
worker() {
    native_step "$work/$1" sh "$native/checked_workers/replay.sh" "$2" "$work/image" "$work/core" "$out/$1"
    jq -es 'length==1' "$work/$1" >/dev/null || fail 'invalid worker report'
}
imports_plan() {
    flow=${MAKOTO_LINKED_FLOW:-$(literal_build linked_flow)}
    calls=${MAKOTO_TEXT_CALLS:-$(literal_build release/text_calls)}
    suite=${MAKOTO_STRING_EVIDENCE:-$(literal_build release/string_evidence)}
    # Flow supplies stack depths for the two validators only.
    for name in simdutf8::valid_utf8 simdutf8::utf8_words; do
        body "$name" >"$work/code"
        jq -cS --arg name "$name" --slurpfile index "$work/index" --slurpfile links "$work/links" '
            {start:.entries[$name].base,starts:([$index[0].functions[][0]]|sort),
             imports:($links[0].imports|sort),probes:($links[0].probes|sort)}' "$work/entries" >"$work/routine"
        native_step "$work/depths" "$flow" one "$work/routine" "$work/code"
        jq -c --arg name "$name" '{($name):.[0]}' "$work/depths"
    done >"$work/stacks"
    jq -cS --slurpfile index "$work/index" --slurpfile links "$work/links" --slurpfile stacks "$work/stacks" '
        ($stacks|add) as $depths | .entries as $e
        | {routines:[("text::empty","text::assign","text::copy","simdutf8::valid_utf8","simdutf8::utf8_words",
                      "simdutf8::utf8_block","payload::valid_utf8")|[$e[.].base,$e[.].code,$depths[.]//[]]],
           starts:[$index[0].functions[][0]],imports:$links[0].imports,probes:($links[0].probes|sort)}
        ' "$work/entries" >"$work/request"
    set -- "$release/text_imports.lean.inc"
    for name in constructor dispatch setup changed tail roots marshal; do
        set -- "$@" "$release/text_calls/$name.lean.inc"
    done
    native_step "$work/transfers" "$calls" "$work/request" "$@"
    head -n 1 "$work/transfers" >"$work/sites"
    tail -n +2 "$work/transfers" >"$work/source"
    worker copy copy_proof
    worker object optimized
    semantics
    jq -cn --rawfile source "$work/source" --slurpfile sites "$work/sites" '[$source,$sites[0]]' |
        jq -cS . >"$work/packet"
    jq -cS --slurpfile object "$work/object" --slurpfile copy "$work/copy" '
        {phase:"imports",semantics:($object[0]+.+{"text::copy":$copy[0]})}' "$work/observed" >"$work/facts"
    native_step "$work/canonical" "$suite" canonical "$work/core"
    native_step "$work/plan" "$bounds" archive "$work/facts" "$work/packet" "$work/image" "$work/canonical"
}

source_text() { jq -erj --arg name "$1" '.modules[]|select(.[0]==$name)[1]' "$work/plan" >"$out/$1.lean"; }
unit() {
    name=$1
    shift
    source_text "$name"
    sh "$release/guard_observer/compile.sh" "$out/$name.lean" "$out" "$@"
}
publish() {
    jq -c '.report' "$work/plan" >"$work/report"
    jq -cS . "$work/report" >"$work/sorted"
    native_step "$out/.report-$$" "$writer" pretty "$work/sorted"
    filename=$(jq -er '.filename' "$work/plan")
    mv "$out/.report-$$" "$out/$filename"
}
# The rows share only the model and the code. Join after every row has replayed.
parallel_rows() {
    workers=$1
    shift
    jq -er '.modules[2:-1][][0]' "$work/plan" >"$work/rows"
    while read -r name; do source_text "$name"; done <"$work/rows"
    # shellcheck disable=SC2016
    xargs -P "$workers" -n 1 sh -ec 'name=$4; tool=$1; out=$2; search=$3
        if [ -n "$search" ]; then exec sh "$tool" "$out/$name.lean" "$out" "$search"
        else exec sh "$tool" "$out/$name.lean" "$out"; fi' row \
        "$release/guard_observer/compile.sh" "$out" "${1:-}" <"$work/rows"
}

replay_vector() {
    vector_plan
    unit Flow
    unit Utf8Progress
    publish
}
replay_scalar() {
    scalar_plan
    unit Utf8ScalarModel
    unit Utf8ScalarCode
    parallel_rows 4
    unit Utf8ScalarProgress
    publish
}

case "$mode" in
    vector) replay_vector ;;
    scalar) replay_scalar ;;
    complete)
        endpoint=$out
        out=$(directory "$endpoint/vector")
        replay_vector
        out=$(directory "$endpoint/scalar")
        replay_scalar
        out=$endpoint
        complete_plan
        unit Utf8Complete "$out:$out/vector:$out/scalar"
        mv "$out/Utf8Complete-axioms.log" "$out/axiom-audit.log"
        publish ;;
    imports)
        imports_plan
        sh "$release/guard_observer/compile.sh" "$native/Flow.lean" "$out"
        unit TextImportCandidate
        publish ;;
    words)
        words_plan
        search=$out:$vector:$scalar
        unit WordsModel "$search"
        unit WordsImage "$search"
        parallel_rows 2 "$search"
        unit WordsComplete "$search"
        publish ;;
esac
case "$mode" in
    imports) jq -r '"Checked \(.memory_sites|length) memory and \(.internal_sites|length) internal transfer sites"' "$work/report" ;;
    complete) jq -r '.main_instruction_bound' "$work/report" ;;
    scalar) jq -r '"Checked \(.checked_states) states with at most \(.scalar_linear.maximum) nonempty-tail instructions"' "$work/report" ;;
    vector) jq -r '"\(.checked_control_points) UTF control points"' "$work/report" ;;
    words) jq -r '
        def text: if type=="object" then "{"+(to_entries|map((.key|text)+": "+(.value|text))|join(", "))+"}"
            elif type=="array" then "["+(map(text)|join(", "))+"]"
            elif type=="string" then "\u0027"+.+"\u0027" elif .==true then "True" elif .==false then "False"
            elif .==null then "None" else tostring end;
        {image_sha256,name,start,machine_sha256,words,reachable_semantics_words,scalar_states,vector_rows,
         scalar_maximum,linear_bound,domain,mutation,proof_sha256}|text' "$work/report" ;;
esac
finished=yes
