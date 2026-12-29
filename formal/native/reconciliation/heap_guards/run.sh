#!/bin/sh
# Capture is the only branch that may execute a trusted local model.
# Replay reads user-supplied files as bounded data in a private workspace.
set -eu
profile=$1
shift
case "$profile" in transient|prefix|bank) ;; *) exit 2 ;; esac
here=$(CDPATH='' cd -- "$(dirname "$0")/.." && pwd)
usage() {
    echo "usage: sail_heap_${profile}.sh --run DIR --output DIR --lean-bin DIR [--build DIR --request FILE] [--gmp DIR]"
    if [ "$profile" != bank ]; then echo "       sail_heap_${profile}.sh --controls"; fi
}
controls=no run='' output='' lean='' request='' build='' gmp=/opt/homebrew/opt/gmp
if [ "$#" = 1 ] && [ "$profile" != bank ] && [ "$1" = --controls ]; then controls=yes; shift; fi
while [ "$#" -gt 0 ]; do
    case $1 in -h|--help) usage; exit 0 ;; esac
    if [ "$#" -lt 2 ] || [ -z "$2" ]; then usage >&2; exit 2; fi
    case $1 in
        --build) build=$2 ;;
        --request) request=$2 ;;
        --run) run=$2 ;;
        --output) output=$2 ;;
        --lean-bin) lean=$2 ;;
        --gmp) gmp=$2 ;;
        *) usage >&2; exit 2 ;;
    esac
    shift 2
done
if [ "$controls" = no ] && { [ -z "$run" ] || [ -z "$output" ] || [ -z "$lean" ]; }; then
    usage >&2
    exit 2
fi
if [ -n "$build$request" ]; then
    if [ -z "$build" ] || [ -z "$request" ]; then
        echo 'supply both --build and --request or neither' >&2
        exit 1
    fi
    sh "$here/heap_capture/run.sh" "$profile" "$build" "$request" "$run" "$gmp"
fi
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
work=$(CDPATH='' cd -- "$work" && pwd)
build_reader() {
    mkdir "$work/$1"
    cp -R "$here/$1/src" "$here/$1/Kamotsu.toml" "$work/$1/"
    "${KAMOTSU:-kamotsu}" --package "$work/$1" build >&2
    echo "$work/$1/target/debug/$1"
}
guards=${HEAP_GUARDS:-$(build_reader heap_guards)}
if [ "$controls" = yes ]; then
    case $profile in
        prefix)
            run=${MAKOTO_TEST_PREFIX_RUN:-}
            previous=${MAKOTO_TEST_PREFIX_LEAN:-}
            module=HeapPrefixControls
            sh "$here/heap_guards/dictionary.sh" "$guards" "$work"
            ;;
        transient)
            run=${MAKOTO_TEST_TRANSIENT_RUN:-}
            previous=${MAKOTO_TEST_TRANSIENT_LEAN:-}
            module=HeapTransientControls
            if [ -z "$run" ] && { [ -z "$previous" ] || [ -z "${MAKOTO_TEST_LEAN_BIN:-}" ]; }; then
                sh "$here/heap_guards/test.sh" "$guards"
            fi
            ;;
    esac
fi
if [ -n "$run" ]; then
    witnesses=${HEAP_WITNESSES:-$(build_reader heap_witnesses)}
    case $profile in
        transient)
            monitor=${HEAP_MONITOR:-$(build_reader heap_monitor)}
            "$monitor" epoch "$run" >"$work/epoch"
            "$guards" single "$run" "$work" "$work/epoch" >"$work/stats"
            "$witnesses" records 2 "$work/heap.bin" >"$work/spans"
            ;;
        prefix|bank)
            if [ "$profile" = bank ]; then
                "$guards" bank-code "$run" >"$work/HeapBankData.lean"
            fi
            "$guards" "$profile" "$run" "$work" >"$work/stats"
            "$witnesses" records 97 "$work/heap.bin" >"$work/spans"
            ;;
    esac
    if [ "$profile" != bank ]; then
        "$witnesses" expression 52 "$work/entries" >"$work/lifetimes"
        "$witnesses" expression 76 "$work/operations" >"$work/trace"
    fi
    case $profile in
        transient) "$guards" source "$work" >"$work/HeapTransientData.lean" ;;
        prefix)
            "$witnesses" expression 10 "$work/nodes" >"$work/trees"
            "$witnesses" expression 6 "$work/chunks" >"$work/intervals"
            "$witnesses" expression 30 "$work/points" >"$work/boundaries"
            "$guards" prefix-source "$work" >"$work/HeapPrefixData.lean"
            "$guards" index "$work" >"$work/HeapPrefixIndex.lean"
            cp "$here/HeapPrefixChecks.lean" "$work/"
            ;;
    esac
fi
if [ "$controls" = yes ]; then
    if [ -n "$run" ]; then
        sh "$here/heap_guards/controls.sh" "$guards" "$work" "$profile" "$run"
    fi
    if [ -n "$previous" ] && [ -n "${MAKOTO_TEST_LEAN_BIN:-}" ]; then
        modules=$(CDPATH='' cd -- "$previous" && pwd)
        bin=$(CDPATH='' cd -- "$MAKOTO_TEST_LEAN_BIN" && pwd)
        cp "$here/$module.lean" "$work/"
        (cd "$work"
         export LEAN_PATH="$work:$modules" PATH="$bin:$PATH"
         "$bin/lean" -s65536 -j1 -DwarningAsError=true -o "$module.olean" "$module.lean"
         "$bin/leanchecker" "$module")
    fi
    exit 0
fi
batch=${BATCH_ADAPTER:-$(build_reader batch_adapter)}
case $profile in
    transient)
        "$witnesses" prepare "$work/heap.bin" 2 "$work" "$run" epoch "$work/epoch" >"$work/base"
        "$guards" extend "$work/base" "$work/stats" "$work/heap.bin" >"$work/facts"
        ;;
    prefix)
        "$witnesses" prepare "$work/heap.bin" 97 "$work" "$run" plain >"$work/base"
        "$guards" prefix-facts "$work" >"$work/facts"
        ;;
    bank) "$guards" bank-facts "$work" >"$work/facts" ;;
esac
"$witnesses" extend "$profile" "$work/facts" >"$work/inputs"
sh "$here/heap_witnesses/qualify.sh" "$witnesses" "$batch" "$work" "$lean" "$output" >"$work/reply"
if [ "$profile" = transient ]; then
    "$guards" result "$work/stats" "$work/reply"
else
    "$guards" entry-result "$work/facts" "$work/reply"
fi
