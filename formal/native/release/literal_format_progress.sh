#!/bin/sh
# Run the native literal observers and replay the resulting Lean modules.
set -eu
native=$(CDPATH='' cd -- "$(dirname "$0")/.." && pwd -P)
usage() {
    echo 'usage: literal_format_progress.sh [--parse] IMAGE CORE OUT UTF8 CRC16 CONTROL [--vector DIR] [--scalar DIR]'
    echo '       literal_format_progress.sh --domains IMAGE CORE OUT [--replay DIR]'
    echo '       literal_format_progress.sh --slots IMAGE CORE OUT'
    echo '       --parse also accepts --replay DIR'
}
invalid() { usage >&2; exit 2; }
absolute() { CDPATH='' cd -- "$1" && pwd -P; }
image='' core='' out='' utf='' crc='' control='' vector='' scalar='' replay=''
mode=format
while [ "$#" -gt 0 ]; do
    case "$1" in
        -h|--help) usage; exit 0 ;;
        --parse|--domains|--slots)
            [ "$mode" = format ] || invalid
            mode=${1#--} ;;
        --vector|--scalar|--replay)
            [ "$#" -ge 2 ] && [ -n "$2" ] || invalid
            case "$1" in --vector) vector=$2 ;; --scalar) scalar=$2 ;; --replay) replay=$2 ;; esac
            shift ;;
        --vector=*) vector=${1#*=} ;;
        --scalar=*) scalar=${1#*=} ;;
        --replay=*) replay=${1#*=} ;;
        -*) invalid ;;
        *) if [ -z "$image" ]; then image=$1
           elif [ -z "$core" ]; then core=$1
           elif [ -z "$out" ]; then out=$1
           elif [ -z "$utf" ]; then utf=$1
           elif [ -z "$crc" ]; then crc=$1
           elif [ -z "$control" ]; then control=$1
           else invalid
           fi ;;
    esac
    shift
done
[ -n "$out" ] || invalid
if [ -n "$replay" ]; then
    case "$mode" in parse|domains) replay=$(absolute "$replay") ;; *) invalid ;; esac
fi
selection=codec
case "$mode" in
    parse|format)
        [ -n "$control" ] || invalid
        utf=$(absolute "$utf")
        crc=$(absolute "$crc")
        control=$(absolute "$control")
        vector=$(absolute "${vector:-$utf/vector}")
        scalar=$(absolute "${scalar:-$utf/scalar}") ;;
    domains|slots)
        [ -z "$utf$vector$scalar" ] || invalid
        if [ "$mode" = domains ]; then selection=loans; fi ;;
esac
work=$(mktemp -d "${TMPDIR:-/tmp}/literal-progress.XXXXXXXX")
pending=''
trap 'rm -rf "$work"; if [ -n "$pending" ]; then rm -f "$pending"; fi' EXIT
trap 'exit 1' HUP INT TERM
work=$(absolute "$work")
. "$native/release/literal_tools.sh"
literal_prepare
mkdir -p "$out"
out=$(absolute "$out")
publish() {
    [ ! -d "$out/$1" ] || exit 1
    pending=$(mktemp "$out/.literal.XXXXXXXX")
    "$machine" file "$work/report" > "$pending"
    mv -f "$pending" "$out/$1"
    pending=''
}
compile() (
    folder=$1
    module=$2
    export LEAN_PATH="$3"
    log=$folder/$module-axioms.log
    cd "$formal"
    lean -j1 -DwarningAsError=true -R "$folder" -o "$folder/$module.olean" "$folder/$module.lean" > "$log" || {
        cat "$log" >&2; exit 1;
    }
    if grep -Eq 'sorryAx|Lean\.ofReduceBool' "$log"; then cat "$log" >&2; exit 1; fi
    leanchecker "$module"
)
if [ "$mode" = domains ]; then
    claims=${MAKOTO_LITERAL_LOANS:-$(literal_build release/literal_loans)}
    package=$release/literal_loans
    literal_run loans > "$work/loans"
    literal_run prefix > "$work/prefix"
    literal_run wrapper > "$work/wrapper"
    literal_run helper > "$work/helper"
    "$claims" "$work/loans" "$work/prefix" "$work/wrapper" "$work/helper" \
        "$package/Wrappers.lean.inc" > "$work/wrappers"
    mkdir -p "$out/wrappers"
    jq -erj '.[0]' "$work/wrappers" > "$out/wrappers/LiteralWrappers.lean"
    literal_lean "$out/wrappers" LiteralWrappers plain
    for key in parse0 cache0 cache1 cache2 cache3; do
        jq -ec --arg key "$key" '.claims[$key]' "$work/loans" > "$work/claim"
        literal_audit "$out/$key" SliceDistance
        "$claims" --domain "$work/claim" "$package/Domain.lean.inc" "$native/core_axioms.lean.inc" \
            > "$out/$key/LiteralLoans.lean"
        literal_lean "$out/$key" LiteralLoans "${replay:+$replay/$key}"
    done
    "$machine" loan-receipt "$work/wrappers" "$work/image" > "$work/report"
    publish domains.json
    exit 0
fi
if [ "$mode" != slots ]; then
    fixture=${MAKOTO_FIXTURE_PROGRESS:-$(literal_build release/fixture_progress)}
    literal_run "$mode-info" > "$work/info"
fi
if [ "$mode" = parse ]; then
    observer=${MAKOTO_PROGRESS_AUDIT:-$(literal_build release/progress_audit)}
    paths=${MAKOTO_PARSE_PATHS:-$(literal_build release/parse_paths)}
    package=$release/parse_paths
    literal_run parser > "$work/parser"
    : > "$work/empty"
    "$fixture" --check "$work/info" "$work/image" "$work/parser" "$work/empty" "$utf" "$crc" >/dev/null
    literal_run parse > "$work/packet"
    jq -erj '.[0]' "$work/packet" > "$work/claim"
    "$reader" index "$work/image" > "$work/index"
    literal_run environment "$work/index" > "$work/env"
    "$observer" edges "$work/env" "$work/parser" > "$work/edges"
    "$machine" scan "$work/info" "$work/edges" > "$work/scan"
    "$paths" "$work/scan" "$work/parser" "$work/claim" "$native/core_axioms.lean.inc" \
        "$package/Arguments.lean.inc" "$release/scan_bytes.lean.inc" \
        "$release/literal_parse_progress.lean.inc" "$package/Progress.lean.inc" > "$work/progress"
    mkdir -p "$out/arguments"
    jq -erj '.[0]' "$work/progress" > "$out/arguments/ParseArguments.lean"
    jq -erj '.[1]' "$work/progress" > "$out/ParseProgress.lean"
    literal_lean "$out/arguments" ParseArguments "$replay"
    compile "$out" ParseProgress "$out:$out/arguments:$utf:$vector:$scalar:$crc:$control"
    "$machine" parse-final "$work/info" "$work/packet" "$work/progress" > "$work/done"
    "$fixture" --parse "$work/done" "$work/image" "$work/parser" "$out/ParseProgress.lean" \
        "$utf" "$crc" "$out/arguments" > "$work/report"
    publish literal-parse-progress.json
    jq -er '.entry' "$work/report"
    exit 0
fi
projection=${MAKOTO_TERM_PROJECTION:-$(literal_build release/term_projection)}
literal_run helper > "$work/helper"
if [ "$mode" = format ]; then
    literal_run wrapper > "$work/wrapper"
    "$fixture" --check "$work/info" "$work/image" "$work/helper" "$work/wrapper" "$utf" "$crc" >/dev/null
else
    slots=${MAKOTO_SLOT_CLAIMS:-$(literal_build release/slot_claims)}
    literal_run slot-info > "$work/info"
    cp "$native/Flow.lean" "$out/Flow.lean"
    cp "$release/ControlBounds.lean.inc" "$out/ControlBounds.lean"
    { printf 'import Flow\n'; cat "$release/guards.lean.inc"; } > "$out/GuardModel.lean"
    cp "$release/link_register.lean.inc" "$out/LinkRegister.lean"
    cp "$release/link_slot_memory.lean.inc" "$out/LinkSlotMemory.lean"
    cp "$release/link_slot_memory_literal.lean.inc" "$out/LiteralWrite.lean"
    for module in Flow ControlBounds GuardModel LinkRegister LinkSlotMemory LiteralWrite; do
        compile "$out" "$module" "$out"
    done
fi
for bits in 0 1 2 3; do
    folder=$out/cache$bits
    literal_run cases "$bits" > "$work/trace"
    "$projection" formatter "$work/trace" "$release/term_projection/FormatCases.lean.inc" \
        "$release/literal_format_capacity.lean.inc" "$release/literal_format_partition.lean.inc" \
        "$native/core_axioms.lean.inc" > "$work/case$bits"
    literal_audit "$folder" SliceDistance
    jq -erj '.[5]' "$work/case$bits" > "$folder/FormatCases$bits.lean"
    literal_lean "$folder" "FormatCases$bits" plain
    if [ "$mode" = slots ]; then literal_run stores "$bits" > "$work/store$bits"; fi
done
if [ "$mode" = format ]; then
    "$machine" format-final "$work/info" "$work/case0" "$work/case1" "$work/case2" "$work/case3" > "$work/done"
    "$fixture" --format "$work/done" "$work/image" "$work/helper" "$work/wrapper" "$utf" "$crc" "$out" \
        "$release/literal_format_progress.lean.inc" "$release/fixture_progress/Formatter.lean.inc" > "$work/format"
    jq -erj '.[1]' "$work/format" > "$out/FormatProgress.lean"
    compile "$out" FormatProgress "$out:$utf:$vector:$scalar:$crc:$control:$out/cache0:$out/cache1:$out/cache2:$out/cache3"
    jq -ec '.[0]' "$work/format" > "$work/report"
    publish literal-format-progress.json
    jq -ec '.entries' "$work/report"
else
    "$machine" slot-final "$work/info" "$work/case0" "$work/case1" "$work/case2" "$work/case3" \
        "$work/store0" "$work/store1" "$work/store2" "$work/store3" > "$work/done"
    package=$release/slot_claims
    "$slots" "$work/done" "$work/helper" "$package/Route.lean.inc" "$package/Window.lean.inc" \
        "$package/snippets.json" > "$work/windows"
    jq -erj '.[0]' "$work/windows" > "$out/LiteralMachine.lean"
    compile "$out" LiteralMachine "$out"
    for bits in 0 1 2 3; do
        folder=$out/cache$bits
        jq -erj --argjson bits "$bits" '.[1][$bits]' "$work/windows" > "$folder/LiteralWindows$bits.lean"
        compile "$folder" "LiteralWindows$bits" "$folder:$out"
    done
    "$machine" slot-receipt "$work/windows" "$work/image" "$work/core" \
        "$out/cache0/LiteralWindows0.lean" "$out/cache1/LiteralWindows1.lean" \
        "$out/cache2/LiteralWindows2.lean" "$out/cache3/LiteralWindows3.lean" > "$work/report"
    publish link-slot-literal.json
    "$machine" report "$work/report"
fi
