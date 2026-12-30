#!/bin/sh
# Bind the measured image, disassembly, caller and adapter to the same
# archived Delta release. All executable tools come from this checkout.
set -eu
usage() {
    echo 'usage: deferred_verify.sh --archive DIR --output DIR [--caller] (--lean-bin DIR [--objdump FILE] | --emit [--listing FILE | --objdump FILE])'
}
invalid() { usage >&2; exit 2; }
archive='' output='' tools='' objdump='' listing='' caller=0 emit=0
while test "$#" -gt 0; do
    case $1 in
        --help|-h) usage; exit 0 ;;
        --caller) caller=1; shift; continue ;;
        --emit) emit=1; shift; continue ;;
        --archive|--output|--lean-bin|--objdump|--listing)
            test "$#" -gt 1 || invalid
            flag=$1 value=$2; shift 2 ;;
        --archive=*|--output=*|--lean-bin=*|--objdump=*|--listing=*)
            flag=${1%%=*} value=${1#*=}; shift ;;
        *) invalid ;;
    esac
    test -n "$value" || invalid
    case $value in /*) path=$value ;; *) path=$PWD/$value ;; esac
    case $flag in
        --archive) archive=$path ;;
        --output) output=$path ;;
        --lean-bin) tools=$path ;;
        --objdump) case $value in */*) objdump=$path ;; *) objdump=$value ;; esac ;;
        --listing) listing=$path ;;
    esac
done
test -n "$archive" && test -n "$output" || invalid
if test -e "$output" || test -L "$output"; then echo 'use a fresh output directory' >&2; exit 2; fi
if test "$emit" = 1; then
    test -z "$tools" || invalid
    if test "$caller" = 1; then test -z "$listing$objdump" || invalid; fi
    if test -n "$listing"; then test -z "$objdump" || invalid; fi
else
    test -n "$tools" && test -x "$tools/lean" && test -x "$tools/leanchecker" && test -z "$listing" || invalid
fi
if test "$caller" = 1; then archive=$archive/validation; fi
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
catalog=$here/proof_series/derivations.json
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
work=$(CDPATH='' cd -- "$work" && pwd)
tool() {
    src=$here/$1
    if test "$1" = image; then src=$here/../image; fi
    mkdir "$work/$1"
    cp -R "$src/src" "$src/Kamotsu.toml" "$work/$1/"
    "${KAMOTSU:-kamotsu}" --package "$work/$1" build >&2
    echo "$work/$1/target/debug/$1"
}
audit=${MAKOTO_DEFERRED_CHECKS:-$(tool deferred_checks)}
"$audit" audit-image "$here" "$archive" >"$work/image.data"
image=${MACHO_IMAGE:-$(tool image)}
timed=${TIMED_CLOSURE:-$(tool timed_closure)}
adapter=${BATCH_ADAPTER:-$(tool batch_adapter)}
"$image" index "$work/image.data" >"$work/index"
"$timed" caller-select "$work/image.data" "$work/index" >"$work/keys"
"$image" code "$work/image.data" "$work/keys" >"$work/code"
"$audit" audit-parts "$here" "$work" >"$work/addresses"
read -r start wrapper target panic <"$work/addresses"
"$timed" read "$work/closure" "$start" "$wrapper" "$panic" >"$work/calls"
"$adapter" project "$wrapper" "$target" "$work/bridge" >"$work/adapter"

batch_sources() {
    llvm=${MAKOTO_LLVM_BATCH:-$(tool llvm_batch)}
    if test -n "$listing"; then
        cat <"$listing" >"$work/listing"
    else
        if test -z "$objdump"; then
            objdump=$(command -v llvm-objdump || xcrun --find llvm-objdump)
        fi
        mkdir "$work/disassemble"
        cp "$work/image.data" "$work/disassemble/image"
        symbol=_makoto_23niue_fee_reconciliation_14reconciliation_record_batch
        (cd "$work/disassemble" && "$objdump" "--disassemble-symbols=$symbol" --print-imm-hex image) >"$work/listing"
    fi
    "$llvm" listing 5 "$target" 354 "$work/listing" "$work/body" >"$work/ops"
    "$timed" changes "$work/closure" "$start" "$wrapper" "$panic" >"$work/gap"
    "$adapter" controls "$wrapper" "$target" "$work/bridge" >"$work/controls"
    "$audit" audit-deferred "$here" "$work" >"$work/result"
}

caller_sources() {
    check=${MAKOTO_CALLER_CHECKS:-$(tool caller_checks)}
    "$timed" controls "$work/closure" "$start" "$wrapper" "$panic" >"$work/edits"
    "$audit" audit-prepare "$here" "$work" >"$work/inputs"
    "$check" common "$work/bridge" "$work/inputs" "$here/Wrapper.lean.in" "$here/Chunks.lean" \
        "$here/Timed.lean.in" "$here/AdapterCall.lean.in" >"$work/common"
    "$check" image "$work/closure" "$work/altered" "$here/DeferredImage.lean.in" >"$work/DeferredImage.lean"
    "$audit" audit-caller "$here" "$work" >"$work/result"
}

# Emit only data for the independent archive reader or parallel stack proof.
if test "$emit" = 1; then
    if test "$caller" = 1; then caller_sources; else batch_sources; fi
    mkdir "$output"
    cp "$work/result" "$output/result"
    if test "$caller" = 0; then cp "$work/body" "$work/ops" "$work/listing" "$work/addresses" "$output/"; fi
    exit 0
fi

rows=${MAKOTO_DELTA_ROWS:-$(tool delta_rows)}
series=${MAKOTO_PROOF_SERIES:-$(tool proof_series)}
MAKOTO_DELTA_ROWS="$rows" MAKOTO_PROOF_SERIES="$series" sh "$here/delta_verify.sh" \
    --archive "$archive" --lean-bin "$tools" --output "$output" >&2
output=$(CDPATH='' cd -- "$output" && pwd)

compile() {
    "$audit" audit-stage "$work" "$output" >"$work/modules"
    (
        cd "$output"
        export LEAN_PATH="$output" PATH="$tools:$PATH"
        "$tools/lean" --version >"$work/version"
        if test "$1" = caller; then set -- -DautoImplicit=false -DwarningAsError=true; else set --; fi
        while IFS= read -r name; do
            echo "Checking $name.lean" >&2
            {
                "$tools/lean" -j1 -s65536 "$@" -o "$name.olean" "$name.lean" </dev/null
                "$tools/leanchecker" "$name" </dev/null
            } >"$name.log" 2>&1
        done <"$work/modules"
    )
    "$audit" "$2" "$work" "$output" >"$work/meta"
    "$series" derive "$1" "$catalog" "$work/sources" "$work/meta" "$output" >"$work/report"
    "$rows" delta-report "$work/report" >"$work/pretty"
    cp "$work/pretty" "$output/$1-report.json"
}
batch_sources
cp "$work/listing" "$output/deferred-llvm.txt"
compile deferred audit-meta
if test "$caller" = 1; then
    caller_sources
    rm "$work/sources"
    compile caller audit-caller-meta
    "$audit" audit-summary "$work" caller
else
    "$audit" audit-summary "$work" deferred
fi
