#!/bin/sh
# The checked Makoto planner drives the COCO recorder. Keep compilation,
# proposal assertions and the paired timer outside the binding host.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
if [ -d "$here/archives" ]; then here=$(CDPATH='' cd "$here/archives" && pwd -P); fi
usage() {
    echo "usage: $0 --previous POLICY [--current POLICY] --out FILE [--short-batches] [--reverse-layout] [--vary-dimensions | --collide-dimensions | --evict-dimensions | --overflow-dimensions] [--single-unit]"
    echo "       $0 --previous POLICY --check-inputs [--movable N]"
    echo "       $0 --previous POLICY --prepare DIR"
    echo "Timing defaults to the next policy from retraced through ridge6. See studies/README.md for diagnostics."
    exit "$1"
}
previous='' current='' mode='' out='' movable=1 short=0 reverse=0 unit=0 dim=0
while [ "$#" -gt 0 ]; do
    opt=$1
    shift
    case $opt in
        --help|-h) usage 0 ;;
        --previous|--current|--out|--prepare|--movable|--kamotsu)
            [ -n "${1:-}" ] || usage 2 >&2
            case $opt in
                --previous) previous=$1 ;;
                --current) current=$1 ;;
                --out|--prepare) [ -z "$mode" ] || usage 2 >&2; mode=$opt; out=$1 ;;
                --movable) movable=$1 ;;
                --kamotsu) echo "using the self-hosted MAKOTO_SEED, ignoring --kamotsu" >&2 ;;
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
if [ "$mode" != --out ] && [ "$short$reverse$unit$dim$current" != 0000 ]; then usage 2 >&2; fi
if [ "$mode" != --check-inputs ] && [ "$movable" != 1 ]; then usage 2 >&2; fi
if [ "$mode" = --prepare ] && [ ! -d "$out" ]; then usage 2 >&2; fi
if [ "$mode" = --out ] && { [ -e "$out" ] || [ -L "$out" ]; }; then
    echo "refusing to overwrite $out" >&2
    exit 1
fi
tmp=$(mktemp -d "${TMPDIR:-/tmp}/optimizer-overhead.XXXXXXXX")
tmp=$(CDPATH='' cd "$tmp" && pwd -P)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
seed=${MAKOTO_SEED:-$here/../../../target/toolchain/makoto-seed}
learn=$here/../../../toolchain/learn
builder=$here/overhead/build.sh
if [ "$previous" -ef "$here/regions/previous.mkt" ]; then previous=ridge6; fi
if [ "$mode" = --out ]; then
    profile=$(sh "$builder" profile "$previous")
    set -- $profile
    nominal=$3
    if [ -z "$current" ]; then current=$(sh "$builder" name "$(($1+1))"); fi
    sh "$builder" profile "$current" > /dev/null
else
    revision=$(sh "$here/historical.sh" revision "$previous")
    nominal=$previous
fi
if [ "$mode" = --prepare ]; then
    sh "$here/historical.sh" costs "$nominal" "$out/costs.bin"
    exit 0
fi
sh "$learn/build.sh" "$seed" "$tmp/pack" pack
. "$here/coco/build.sh"
coco_costs "$here" "$tmp" "$seed" "$nominal"
if [ "$mode" = --check-inputs ]; then
    sh "$learn/build.sh" "$seed" "$tmp/compare" check-inputs "$revision"
    (cd "$tmp" && ./compare "$movable") > "$tmp/check"
    "$tmp/pack" 3 "$tmp/check"
    exit 0
fi
if [ "$reverse" = 1 ]; then
    sh "$builder" "$seed" "$tmp/timer" "$current" "$previous" "$unit"
else
    sh "$builder" "$seed" "$tmp/timer" "$previous" "$current" "$unit"
fi
"$tmp/timer/measure" "$short" "$dim" 0 < "$tmp/costs.bin" > "$tmp/timings"
"$tmp/pack" 2 "$tmp/timings" "$out" "$short" "$dim" "$reverse"
