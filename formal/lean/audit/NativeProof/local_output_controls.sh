#!/usr/bin/env bash
# Exercise write completion, malformed stdio uses and live cross-file ordering.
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
work=$(mktemp -d "${TMPDIR:-/tmp}/output-journal.XXXXXXXX")
work=$(cd "$work" && pwd -P)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [[ -z ${OUTPUT_JOURNAL:-} ]]; then
    cp -R "$here/output_journal/"{Kamotsu.toml,src} "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    export OUTPUT_JOURNAL=$work/target/debug/output_journal
fi
fixture() (
    local name=$1
    shift
    mkdir "$work/$name"
    cd "$work/$name"
    cp "$here/local_output_observe.c" "$here/output_journal/controls.c" .
    cc -std=c11 -O2 -Wall -Wextra -Werror "$@" controls.c -o controls
    ./controls valid > out 2> err
    printf 'a1d\n' | cmp - out
    printf 'c\n' | cmp - err
    printf 'b2f\n' | cmp - plain.search
    printf 'e\ng\n' | cmp - lookup.log
    printf 'x\ny\n' | cmp - transfer.log
    printf 'Ac\nTx\nTy\nRa1d\nLe\nPb2f\nLg\n' | cmp - output.lines
    printf 'ATTRLPL' > order
    "$OUTPUT_JOURNAL" check output.lines order err plain.search out transfer.log lookup.log
    rm output.lines
    for edit in path first standard duplicate fragment unclosed truncate unfinished format line journal; do
        rm -f transfer.log
        status=0
        ./controls "$edit" > out 2> err || status=$?
        if [[ $status != 1 || -e output.lines ]] || ! grep -q 'output observer line ' err || grep -q Sanitizer err; then
            echo "wrong rejection for $edit" >&2
            exit 1
        fi
    done
    echo "Checked all five destinations and seven completed lines with $name. Rejected 11 output errors."
)
live() {
    if [[ -n $history ]]; then
        python3 -B "$here/local_guard_capture.py" --history "$history" --output-controls \
            ${swaps[@]+"${swaps[@]}"} "$@"
    fi
}
fixture 'ordinary C'
live
fixture 'ASan and UBSan' -fsanitize=address,undefined -fno-sanitize-recover=all -fno-omit-frame-pointer
live --sanitize
