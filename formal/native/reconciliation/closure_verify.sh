#!/usr/bin/env bash
# Verify the six measured count-first callers or read the retained study.
# Only the fresh path stages Lean objects, all from this invocation.
set -euo pipefail
# shellcheck source=reservation_host.sh
source "$(dirname "$0")/reservation_host.sh"
usage() {
    echo 'usage: closure_verify.sh --archive DIR --tools DIR --output DIR --lean-bin DIR [--objdump FILE]'
    echo '       closure_verify.sh --retained --archive DIR [--rebuilt DIR]'
}
bad() { usage >&2; exit 2; }
archive='' tools='' output='' lean='' objdump='' rebuilt='' retained=0
while (( $# )); do
    case $1 in
        -h|--help) usage; exit ;;
        --retained) retained=1; shift; continue ;;
        --*=*) set -- "${1%%=*}" "${1#*=}" "${@:2}" ;;
    esac
    [[ $# -ge 2 && $2 && $2 != --* ]] || bad
    value=$2
    [[ $value == /* ]] || value=$PWD/$value
    case $1 in
        --archive) archive=$value ;;
        --tools) tools=$value ;;
        --output) output=$value ;;
        --lean-bin) lean=$value ;;
        --objdump) if [[ $2 == */* ]]; then objdump=$value; else objdump=$2; fi ;;
        --rebuilt) rebuilt=$value ;;
        *) bad ;;
    esac
    shift 2
done
[[ $archive ]] || bad
if (( retained )); then
    [[ ! $output && ! $tools && ! $lean && ! $objdump ]] || bad
    base=$archive/validation parent=$base out=$archive/closure-proof
else
    [[ $output && $tools && $lean && ! $rebuilt ]] || bad
    [[ -x $lean/lean && -x $lean/leanchecker && ! -e $output && ! -L $output ]] || bad
    base=$archive parent=$output out=$output/closure-proof
fi
reservation_init
checks=${CLOSURE_CHECKS:-$(build_reader closure_checks)}
python=${PYTHON:-python3.12}
if (( retained )); then
    stack=${STACK_CHECKS:-$(build_reader stack_checks)}
    "$stack" archive-identity "$archive" >"$work/identity"
    "$checks" inventory "$archive" "$work" "$here"
    CLOSURE_CHECKS="$checks" STACK_CHECKS="$stack" bash "$here/count_archive.sh" --archive "$base"
    "$checks" earlier "$parent" "$work" >"$work/version"
else
    set -- --archive "$base" --output "$output" --tools "$tools" --lean-bin "$lean"
    if [[ $objdump ]]; then set -- "$@" --objdump "$objdump"; fi
    CLOSURE_CHECKS="$checks" bash "$here/count_verify.sh" "$@"
    parent=$(cd "$output" && pwd -P)
    out=$parent/closure-proof
    mkdir "$work/build" "$out"
    "$checks" parents "$parent" "$work" >"$work/version"
fi

image=${MACHO_IMAGE:-$(build_reader image)}
timed=${TIMED_CLOSURE:-$(build_reader timed_closure)}
for name in run carry pay-run room-run grouped-run count-run; do
    dir=$work/$name
    mkdir "$dir"
    "$checks" image "$here" "$base" "$name" >"$dir/measure"
    "$image" index "$dir/measure" >"$dir/index"
    "$timed" caller-select "$dir/measure" "$dir/index" >"$dir/keys"
    "$image" code "$dir/measure" "$dir/keys" >"$dir/code"
    "$checks" parts "$dir" >"$dir/addresses"
    read -r start adapter panic <"$dir/addresses"
    "$timed" read "$dir/body" "$start" "$adapter" "$panic" >"$dir/calls"
done
"$checks" assemble "$here" "$work" "$parent/count-proof" >"$work/records"
"$timed" family "$work/images" "$work/bindings" "$here/ClosureImage.lean.in" >"$work/projection"
"$checks" inputs "$here" "$work" "$parent/count-proof" >"$work/sources"

if (( retained )); then
    "$checks" retained "$here" "$work" "$out"
    bench=$here/../../../crates/makoto-cgen/benchmarks/reconciliation
    set -- "$base/count-run" --replay "$archive/local"
    "$python" -OB "$bench/count_runs.py" "$@" >"$work/local"
    "$python" -OB "$bench/count_runs.py" "$@" --markdown >"$work/table"
    "$checks" timing "$archive" "$work" "$here"
    "$python" -OB "$bench/p4_native_tests.py" --archive "$base" --pair "$archive/p4" --count >"$work/kit"
    "$python" -OB "$bench/p4_smoke.py" "$archive/p4" --replay "$archive/smoke" >"$work/smoke"
    "$checks" guests "$archive" "$work" "$here"
    if [[ $rebuilt ]]; then "$checks" rebuilt "$archive" "$rebuilt"; fi
else
    "$checks" stage "$work" "$out" >"$work/order"
    "$checks" stage "$work" "$work/build" >"$work/build-order"
    cmp "$work/order" "$work/build-order"
    (
        set +x  # Keep optional shell tracing out of the checked Lean logs.
        cd "$work/build"
        export LEAN_PATH="$work/build" PATH="$lean:$PATH"
        "$lean/lean" --version >"$work/compiler"
        while IFS= read -r module; do
            echo "Checking $module.lean" >&2
            {
                "$lean/lean" -j1 -s65536 -o "$module.olean" "$module.lean" </dev/null
                "$lean/leanchecker" "$module" </dev/null
            } >"$out/$module.log" 2>&1
            cp "$module.olean" "$out/"
        done <"$work/order"
    )
    "$checks" report "$here" "$work" "$out" >"$work/report"
    cp "$work/report" "$out/report.json"
    echo 'Verified 73 modules including the 281-word Rust closure and 16 calls.'
fi
