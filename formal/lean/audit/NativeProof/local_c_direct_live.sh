#!/usr/bin/env bash
# Compile and check both C variants independently of the Lean derivation.
set -euo pipefail
usage() {
    echo "Usage: $0 --history DIR [--sources DIR] [--first-refusal]"
}
history=
sources=
first=false
while (( $# )); do
    case $1 in
        --history) [[ $# -ge 2 ]] || { usage >&2; exit 2; }; history=$2; shift ;;
        --sources) [[ $# -ge 2 ]] || { usage >&2; exit 2; }; sources=$2; shift ;;
        --first-refusal) first=true ;;
        -h|--help) usage; exit 0 ;;
        *) usage >&2; exit 2 ;;
    esac
    shift
done
if [[ -z $history ]]; then usage >&2; exit 2; fi
history=$(cd "$history" && pwd -P)
here=$(cd "$(dirname "$0")" && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/direct-live.XXXXXXXX")
work=$(cd "$work" && pwd -P)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [[ -n $sources ]]; then
    sources=$(cd "$sources" && pwd -P)
else
    sources=$work/sources
    python3 -B "$here/local_c_direct.py" --history "$history" --stage-c "$sources"
fi
cmp "$history/process.c" "$sources/plain/process.c"
source "$here/first_refusal/tools.sh"
FIRST_REFUSAL=${FIRST_REFUSAL:-$(build_tool first_refusal)}
OUTPUT_JOURNAL=${OUTPUT_JOURNAL:-$(build_tool output_journal)}
TABLE_REPLAY=${TABLE_REPLAY:-$(build_tool table_replay)}
PAYLOAD_TRACE=${PAYLOAD_TRACE:-$(build_tool payload_trace)}
export OUTPUT_JOURNAL TABLE_REPLAY PAYLOAD_TRACE
if [[ $first == true ]]; then "$FIRST_REFUSAL" commands "$cases" > "$work/commands"; fi

refusals() (
    local mode=$1 label=$2 dir=$3 n=0 calls=0 count row total
    cd "$dir"
    while IFS= read -r count; do
        IFS= read -r row
        n=$((n+1))
        mkdir "row$n"
        cd "row$n"
        printf '%s\n%s\n' "$count" "$row" > cmd
        # The observer reads both descriptors back after each stdio call.
        ../observe < cmd 1<> R 2<> A
        if [[ $label == observed ]]; then
            "$FIRST_REFUSAL" observed "$cases" cmd R A transfer.log > requests
            "$SUBMISSION_PLAN" expand requests > expected
            "$SUBMISSION_TRACE" check submissions.bin A plain.search R transfer.log lookup.log output.lines >/dev/null
            total=$("$FIRST_REFUSAL" compare expected submissions.bin)
            calls=$((calls+total))
        else
            "$FIRST_REFUSAL" plain "$cases" cmd R A >/dev/null
        fi
        cd ..
    done < "$work/commands"
    [[ $n == 5 ]] || exit 1
    echo "$mode $label $n single-row first refusals checked"
    if [[ $label == observed ]]; then
        [[ $calls == 243 ]] || exit 1
        echo "$mode $label $calls snapshot stdio calls checked"
    fi
)
capture() {
    local mode=$1 label=$2
    shift 2
    local dir=$work/${mode//\//-}-$label source=$sources/$label file report
    cp -R "$source" "$dir"
    (cd "$dir" && cc -std=c11 -O2 -Wall -Wextra -Werror \
        -DCAPTURE_PAYLOADS -DCAPTURE_ARENA -DCAPTURE_ARENA_FIELDS "$@" table_cases.c -o observe)
    python3 -B "$here/local_guard_capture.py" --history "$history" "--live-$label" "$dir"
    for file in "$dir"/*.c "$source"/*.c; do
        cmp "$source/${file##*/}" "$dir/${file##*/}"
    done
    if [[ ! -f $work/reference ]]; then cp "$dir/reply" "$work/reference"; fi
    report=$("$FIRST_REFUSAL" summary "$dir/reply" "$work/reference")
    echo "$mode $label $report"
    if [[ $first == true ]]; then refusals "$mode" "$label" "$dir"; fi
}
for label in plain observed; do capture ordinary "$label"; done
for label in plain observed; do
    capture ASan/UBSan "$label" -fsanitize=address,undefined -fno-sanitize-recover=all -fno-omit-frame-pointer
done
