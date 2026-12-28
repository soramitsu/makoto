#!/usr/bin/env bash
# Run the two-command matrix against plain and observed C.
set -euo pipefail
usage() {
    echo "Usage: $0 --history DIR [--sources DIR] [--controls]"
}
history=
sources=
controls=false
while (( $# )); do
    case $1 in
        --history) [[ $# -ge 2 ]] || { usage >&2; exit 2; }; history=$2; shift ;;
        --sources) [[ $# -ge 2 ]] || { usage >&2; exit 2; }; sources=$2; shift ;;
        --controls) controls=true ;;
        -h|--help) usage; exit 0 ;;
        *) usage >&2; exit 2 ;;
    esac
    shift
done
if [[ -z $history ]]; then usage >&2; exit 2; fi
history=$(cd "$history" && pwd -P)
here=$(cd "$(dirname "$0")" && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/second-call.XXXXXXXX")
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
second=$here/second_replay/cases.json
SECOND_REPLAY=${SECOND_REPLAY:-$(build_tool second_replay)}
if [[ $controls == true ]]; then SECOND_CONTROLS=${SECOND_CONTROLS:-$(build_tool second_controls)}; fi
"$SECOND_REPLAY" commands "$cases" "$second" > "$work/commands"

readback() {
    "$SUBMISSION_TRACE" check submissions.bin stderr plain.search stdout transfer.log lookup.log output.lines >/dev/null
}

# Run the same public, private and primitive checks for originals and edits.
# A primitive edit must still reproduce the five files and their LF order.
validate() {
    local changed=$1
    if [[ -f requests ]]; then rm requests || return 1; fi
    "$SECOND_REPLAY" "$label" "$cases" "$second" "$index" "$allocator" > public || return 1
    if [[ $label == observed ]]; then
        "$SUBMISSION_PLAN" expand requests > expected || return 1
        if [[ $changed == submissions ]]; then readback || return 1; fi
        "$SECOND_REPLAY" compare > calls || return 1
        if [[ $changed != submissions ]]; then readback || return 1; fi
    else
        printf '0' > calls
    fi
}

reject() {
    local kind=$1 name reason edit file key status
    "$SECOND_CONTROLS" "$kind" stdout stderr transfer.log plain.search lookup.log output.lines submissions.bin > edits
    "$SECOND_REPLAY" unpack > manifest
    while IFS='|' read -r name reason edit; do
        case "$name" in
            stdout) file=stdout; key=0 ;;
            stderr) file=stderr; key=1 ;;
            transfer) file=transfer.log; key=2 ;;
            search) file=plain.search; key=3 ;;
            lookup) file=lookup.log; key=4 ;;
            journal) file=output.lines; key=5 ;;
            submissions) file=submissions.bin; key=6 ;;
            *) return 1 ;;
        esac
        if cmp -s "$file" "$edit"; then echo "ineffective $kind $file $edit" >&2; return 1; fi
        mv "$file" original
        mv "$edit" "$file"
        status=0
        validate "$name" >out 2>err || status=$?
        if [[ $status != 1 || -s out ]] || ! printf '%s\n' "$reason" | cmp -s - err; then
            echo "$mode $allocator $kind $file $edit expected '$reason', got exit $status" >&2
            cat err >&2
            return 1
        fi
        mv original "$file"
        rejected[key]=$((rejected[key]+1))
    done < manifest
}

capture() (
    local mode=$1 allocator=$2 label=$3
    shift 3
    local base=$work/${mode//\//-}-$allocator-$label source=$sources/$label
    local flags=(-std=c11 -O2 -Wall -Wextra -Werror -DCAPTURE_PAYLOADS -DCAPTURE_ARENA -DCAPTURE_ARENA_FIELDS)
    local rejected=(0 0 0 0 0 0 0) index=0 count first next file summary
    if [[ $allocator == Reuse ]]; then flags+=(-DREUSE_ARENA); fi
    mkdir "$base"
    cd "$base"
    cp -R "$source" source
    (cd source && cc "${flags[@]}" "$@" table_cases.c -o observe)
    while IFS= read -r count; do
        IFS= read -r first
        IFS= read -r next
        mkdir "pair$index"
        cd "pair$index"
        printf '%s\n%s\n%s\n' "$count" "$first" "$next" > cmd
        ../source/observe <cmd 1<>stdout 2<>stderr
        validate original
        printf '%s %s\n' "$(<public)" "$(<calls)" >> ../totals
        if [[ $controls == true && $label == observed ]]; then
            # The fourth first refusal has two one-byte payloads.
            case $index in
                48) reject grant ;;
                56) reject refused ;;
                58) reject miss ;;
            esac
        fi
        cd ..
        index=$((index+1))
    done < "$work/commands"
    [[ $index == 75 ]] || exit 1
    for file in source/*.c "$source"/*.c; do cmp "$source/${file##*/}" "source/${file##*/}"; done
    summary=$("$SECOND_REPLAY" summary "$allocator" "$label")
    echo "$mode $allocator $label $summary"
    if [[ $controls == true && $label == observed ]]; then
        [[ ${rejected[*]} == '3 29 110 15 12 3 12' ]] || exit 1
        echo "$mode $allocator 184 edits rejected {'journal': 3, 'lookup': 12, 'search': 15, 'stderr': 29, 'stdout': 3, 'submissions': 12, 'transfer': 110}"
    fi
)
for mode in ordinary ASan/UBSan; do
    for allocator in System Reuse; do
        for label in plain observed; do
            if [[ $mode == ordinary ]]; then capture "$mode" "$allocator" "$label"
            else capture "$mode" "$allocator" "$label" -fsanitize=address,undefined -fno-sanitize-recover=all -fno-omit-frame-pointer
            fi
        done
    done
done
