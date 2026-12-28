#!/usr/bin/env bash
# Compile independent C programs. Makoto supplies each input and validates
# the complete captures with or without the first-fit registration probe.
set -euo pipefail
usage() {
    echo "Usage: $0 --history DIR [--sources DIR] [--reuse [--controls]]"
}
history=
sources=
reuse=false
controls=false
while (( $# )); do
    case $1 in
        --history) [[ $# -ge 2 ]] || { usage >&2; exit 2; }; history=$2; shift ;;
        --sources) [[ $# -ge 2 ]] || { usage >&2; exit 2; }; sources=$2; shift ;;
        --reuse) reuse=true ;;
        --controls) controls=true ;;
        -h|--help) usage; exit 0 ;;
        *) usage >&2; exit 2 ;;
    esac
    shift
done
if [[ -z $history || ( $controls == true && $reuse == false ) ]]; then usage >&2; exit 2; fi
history=$(cd "$history" && pwd -P)
here=$(cd "$(dirname "$0")" && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/table-rows.XXXXXXXX")
work=$(cd "$work" && pwd -P)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [[ -z $sources ]]; then
    sources=$work/sources
    python3 -B "$here/local_c_direct.py" --history "$history" --stage-c "$sources"
else
    sources=$(cd "$sources" && pwd -P)
fi
cmp "$history/process.c" "$sources/plain/process.c"
if [[ -z ${ROW_REPLAY:-} ]]; then
    cp -R "$here/row_replay/"{Kamotsu.toml,src} "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    ROW_REPLAY=$work/target/debug/row_replay
fi
probe=$here/row_replay/registration.c.inc
capture() (
    local mode=$1 label=$2 layout=$3
    shift 3
    local base=$work/${mode//\//-}-$label-$layout source=$sources/$label
    local variant= action=check index=0
    local flags=(-std=c11 -O2 -Wall -Wextra -Werror -DCAPTURE_PAYLOADS -DCAPTURE_ARENA -DCAPTURE_ARENA_FIELDS)
    mkdir "$base"
    cp -R "$source" "$base/source"
    cd "$base"
    if [[ $layout != system ]]; then
        flags+=(-DREUSE_ARENA)
        variant=' unmodified'
    fi
    if [[ $layout == probe ]]; then
        variant=' registration probe'
        "$ROW_REPLAY" install "$source/table_cases.c" "$probe" > source/table_cases.c
        if [[ $label == observed && $controls == true ]]; then action=controls; fi
    fi
    (cd source && cc "${flags[@]}" "$@" table_cases.c -o observe)
    if [[ $layout == probe ]]; then
        "$ROW_REPLAY" erase source/table_cases.c "$probe" > restored
        cmp restored "$source/table_cases.c"
        mv restored source/table_cases.c
    fi
    "$ROW_REPLAY" commands "$layout" > inputs
    while IFS= read -r count; do
        IFS= read -r first
        IFS= read -r second
        printf '%s\n%s\n%s\n' "$count" "$first" "$second" > "$index.cmd"
        mkdir "run$index"
        # Descriptor readback requires seekable, readable standard streams.
        (cd "run$index" && ../source/observe < "../$index.cmd" 1<> "../$index.out" 2<> "../$index.err")
        if [[ $label == observed ]]; then mv "run$index/lookup.log" "$index.log"; fi
        index=$((index+1))
    done < inputs
    for file in "$source/"*.c; do cmp "$file" "source/${file##*/}"; done
    for file in source/*.c; do test -f "$source/${file##*/}"; done
    summary=$("$ROW_REPLAY" "$action" "$layout" "$label")
    echo "$mode $label$variant $summary"
    if [[ $action == controls ]]; then echo "$mode 73 altered captures rejected"; fi
)
run() {
    local mode=$1
    shift
    for label in plain observed; do
        if [[ $reuse == true ]]; then
            capture "$mode" "$label" reuse "$@"
            capture "$mode" "$label" probe "$@"
        else
            capture "$mode" "$label" system "$@"
        fi
    done
}
run ordinary
run ASan/UBSan -fsanitize=address,undefined -fno-sanitize-recover=all -fno-omit-frame-pointer
