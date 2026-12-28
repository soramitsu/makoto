#!/usr/bin/env bash
# Compare the bytes read back from descriptors with each observed write.
set -euo pipefail
usage() {
    echo "Usage: $0 [--history DIR [--all-swaps]]"
}
history=
swaps=()
while (( $# )); do
    case "$1" in
        --history) [[ $# -ge 2 ]] || { usage >&2; exit 2; }; history=$2; shift ;;
        --all-swaps) swaps=(--all-swaps) ;;
        -h|--help) usage; exit 0 ;;
        *) usage >&2; exit 2 ;;
    esac
    shift
done
if [[ -z $history && ${#swaps[@]} -ne 0 ]]; then
    echo '--all-swaps requires --history' >&2
    exit 2
fi
if [[ -n $history ]]; then history=$(cd "$history" && pwd -P); fi
here=$(cd "$(dirname "$0")" && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/submission-trace.XXXXXXXX")
work=$(cd "$work" && pwd -P)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
build() {
    local name=$1
    mkdir "$work/$name"
    cp -R "$here/$name/"{Kamotsu.toml,src} "$work/$name/"
    "${KAMOTSU:-kamotsu}" --package "$work/$name" build >&2
    echo "$work/$name/target/debug/$name"
}
SUBMISSION_TRACE=${SUBMISSION_TRACE:-$(build submission_trace)}
OUTPUT_JOURNAL=${OUTPUT_JOURNAL:-$(build output_journal)}
export SUBMISSION_TRACE OUTPUT_JOURNAL
if [[ -n $history ]]; then
    SUBMISSION_PLAN=${SUBMISSION_PLAN:-$(build submission_plan)}
    export SUBMISSION_PLAN
fi
fixture() (
    local name=$1
    shift
    mkdir "$work/$name"
    cd "$work/$name"
    cp "$here/local_submission_observe.c" "$here/submission_trace/controls.c" .
    "$SUBMISSION_TRACE" install "$here/local_output_observe.c" > installed
    printf 'ATRPLL' > order
    for edit in original split extra delayed; do
        rm -f plain.search lookup.log transfer.log submissions.bin output.lines
        if [[ $edit == original ]]; then
            cp installed local_output_observe.c
        else
            "$SUBMISSION_TRACE" "$edit" installed > local_output_observe.c
        fi
        cc -std=c11 -O2 -Wall -Wextra -Werror "$@" controls.c -o controls
        # The C observer reads directly from the file descriptors.
        : > A
        : > R
        ./controls 1<> R 2<> A
        printf 'c\n' | cmp - A
        printf 'b2\n' | cmp - plain.search
        printf 'a1\n' | cmp - R
        printf 'x\000\n' | cmp - transfer.log
        printf 'e\nf\n' | cmp - lookup.log
        printf 'Ac\nTx\000\nRa1\nPb2\nLe\nLf\n' | cmp - output.lines
        files=(A plain.search R transfer.log lookup.log)
        "$OUTPUT_JOURNAL" check output.lines order "${files[@]}"
        args=(submissions.bin "${files[@]}" output.lines)
        if [[ $edit == original ]]; then
            "$SUBMISSION_TRACE" binary "${args[@]}"
        else
            status=0
            "$SUBMISSION_TRACE" check "${args[@]}" > out 2> err || status=$?
            [[ $status == 1 && ! -s out ]] || exit 1
            reason='observer disagrees with readback'
            if [[ $edit == extra ]]; then reason='unexpected write'; fi
            printf '%s\n' "$reason" | cmp - err
        fi
    done
    echo "Checked $name submissions including an embedded zero. Rejected 12 binary edits and 3 changed C traces preserving all files and the journal."
)
live() {
    if [[ -n $history ]]; then
        python3 -B "$here/local_guard_capture.py" --history "$history" --submission-controls \
            ${swaps[@]+"${swaps[@]}"} "$@"
    fi
}
fixture 'ordinary C'
live
fixture 'ASan and UBSan' -fsanitize=address,undefined -fno-sanitize-recover=all -fno-omit-frame-pointer
live --sanitize
