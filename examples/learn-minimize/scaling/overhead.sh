#!/bin/sh
# The checked Makoto planner drives the COCO recorder. Keep compilation,
# proposal assertions and the paired Rust timer outside the binding host.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
usage() {
    echo "usage: $0 --previous DIR (--out FILE | --check-inputs) [--movable N] [--short-batches] [--reverse-layout] [--vary-dimensions | --collide-dimensions | --evict-dimensions | --overflow-dimensions] [--single-unit] [--kamotsu PATH]"
    echo "       $0 --previous DIR --prepare DIR [--reverse-layout] [--kamotsu PATH]"
    exit "$1"
}
previous='' mode='' out='' movable=1 short=0 reverse=0 unit=0 dim=0
kamotsu=${KAMOTSU:-kamotsu}
while [ "$#" -gt 0 ]; do
    opt=$1
    shift
    case $opt in
        --help|-h) usage 0 ;;
        --previous|--out|--prepare|--movable|--kamotsu)
            [ -n "${1:-}" ] || usage 2 >&2
            case $opt in
                --previous) previous=$1 ;;
                --out|--prepare) [ -z "$mode" ] || usage 2 >&2; mode=$opt; out=$1 ;;
                --movable) movable=$1 ;;
                --kamotsu) kamotsu=$1 ;;
            esac
            shift ;;
        --check-inputs) [ -z "$mode" ] || usage 2 >&2; mode=$opt ;;
        --short-batches) short=1 ;;
        --reverse-layout) reverse=1 ;;
        --single-unit) unit=1 ;;
        --vary-dimensions|--collide-dimensions|--evict-dimensions|--overflow-dimensions)
            [ "$dim" = 0 ] || usage 2 >&2
            case $opt in
                --vary-dimensions) dim=1 ;;
                --collide-dimensions) dim=2 ;;
                --evict-dimensions) dim=3 ;;
                --overflow-dimensions) dim=4 ;;
            esac ;;
        *) usage 2 >&2 ;;
    esac
done
[ -n "$previous" ] && [ -n "$mode" ] || usage 2 >&2
case $movable in ''|*[!0-9]*) usage 2 >&2 ;; esac
if [ "$mode" = --check-inputs ] && [ "$short$reverse$unit$dim" != 0000 ]; then usage 2 >&2; fi
if [ "$mode" = --out ] && { [ -e "$out" ] || [ -L "$out" ]; }; then
    echo "refusing to overwrite $out" >&2
    exit 1
fi
tmp=$(mktemp -d "${TMPDIR:-/tmp}/optimizer-overhead.XXXXXXXX")
tmp=$(CDPATH='' cd "$tmp" && pwd -P)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
mkdir "$tmp/pkg"
cp -R "$here/overhead/Kamotsu.toml" "$here/overhead/src" "$tmp/pkg/"
"$kamotsu" --package "$tmp/pkg" build >&2
driver=$tmp/pkg/target/debug/optimizer_overhead
"$driver" 0 > "$tmp/plan"
if [ -z "${MAKOTO_SCALE_RESULTS:-}" ]; then
    "$here/build-results.sh" "$tmp" "$kamotsu"
    export MAKOTO_SCALE_RESULTS="$tmp/scale_results"
fi
. "$here/coco/build.sh"
coco_compile "$here" "$tmp" "$kamotsu"
coco_solver "$here" "$tmp" record "$previous"
"$tmp/coco-record" record "$tmp/record/learn.so" < "$tmp/plan" > "$tmp/packets"
"$driver" 1 < "$tmp/packets" > "$tmp/costs.bin"
# The isolated-load studies also use this setup with a third solver.
work=$tmp
if [ "$mode" = --prepare ]; then
    work=$out
    [ ! -e "$work/costs.bin" ] && [ ! -L "$work/costs.bin" ] || exit 1
    cp "$tmp/costs.bin" "$work/"
fi
current=$here/../../../crates/makoto-learn/src
mkdir "$work/current" "$work/previous"
if [ "$reverse" = 1 ]; then
    coco_stage "$previous" "$work/current"
    coco_stage "$current" "$work/previous"
else
    coco_stage "$previous" "$work/previous"
    coco_stage "$current" "$work/current"
fi
case $mode in
    --prepare) exit 0 ;;
    --check-inputs)
        cp "$here/check_inputs.rs" "$tmp/"
        (cd "$tmp" && rustc --edition=2021 -O check_inputs.rs && ./check_inputs "$movable") > "$tmp/check"
        "$driver" 3 "$tmp/check"
        exit 0 ;;
esac
set --
if [ "$short" = 1 ]; then set -- --cfg short_batches; fi
if [ "$unit" = 1 ]; then set -- "$@" -C codegen-units=1; fi
case $dim in
    1) set -- "$@" --cfg vary_dimensions ;;
    2) set -- "$@" --cfg collide_dimensions ;;
    3) set -- "$@" --cfg evict_dimensions ;;
    4) set -- "$@" --cfg overflow_dimensions ;;
esac
cp "$here/overhead.rs" "$tmp/"
(cd "$tmp" && rustc --edition=2021 -O "$@" overhead.rs && ./overhead) > "$tmp/timings"
"$driver" 2 "$tmp/timings" "$out" "$short" "$dim" "$reverse"
