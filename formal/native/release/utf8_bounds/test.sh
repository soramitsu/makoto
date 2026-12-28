#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
temp=$(mktemp -d)
trap 'rm -rf "$temp"' EXIT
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
