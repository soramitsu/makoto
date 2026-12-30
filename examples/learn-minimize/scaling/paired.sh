#!/bin/sh
# Public host for paired solver builds. The native plan is also consumed by
# the result checker to reconstruct the order on every repeat.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
usage() {
    echo "usage: $0 --previous POLICY [--current POLICY] --out FILE [--workers N] [--repeats N] [--scaled | --budget N] [--previous-runtime | --legacy-previous] [--dimensions D ...] [--functions F ...] [--instances I ...]"
    exit "$1"
}
previous="" current="" out="" workers=1 repeats=1 scaled=0 budget="" runtime=normal
dimensions="20 40 80 160 320 640" nd=6
functions="1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21 22 23 24" nf=24
instances="11 12 13 14 15" ni=5
while [ "$#" -gt 0 ]; do
    option=$1
    shift
    case $option in
        --help|-h) usage 0 ;;
        --previous-runtime|--legacy-previous)
            [ "$runtime" = normal ] || usage 2 >&2
            runtime=$option ;;
        --scaled) [ -z "$budget" ] || usage 2 >&2; scaled=1 ;;
        --previous|--current|--out|--workers|--repeats|--budget|--kamotsu)
            [ -n "${1:-}" ] || usage 2 >&2
            case $option in
                --previous) previous=$1 ;;
                --current) current=$1 ;;
                --out) out=$1 ;;
                --workers) workers=$1 ;;
                --repeats) repeats=$1 ;;
                --budget) [ "$scaled" = 0 ] && [ -n "$1" ] || usage 2 >&2; budget=$1 ;;
                --kamotsu) echo "using the self-hosted MAKOTO_SEED, ignoring --kamotsu" >&2 ;;
            esac
            shift ;;
        --dimensions|--functions|--instances)
            values="" count=0
            while [ "$#" -gt 0 ]; do
                case $1 in --*) break ;; ''|*[!0-9]*) usage 2 >&2 ;; esac
                values="$values $1"
                count=$((count+1))
                shift
            done
            [ "$count" -gt 0 ] || usage 2 >&2
            case $option in
                --dimensions) dimensions=$values; nd=$count ;;
                --functions) functions=$values; nf=$count ;;
                --instances) instances=$values; ni=$count ;;
            esac ;;
        *) usage 2 >&2 ;;
    esac
done
case $workers in ''|*[!0-9]*) usage 2 >&2 ;; esac
[ "$workers" -gt 0 ] && [ -n "$previous" ] && [ -n "$out" ] || usage 2 >&2
[ ! -e "$out" ] && [ ! -L "$out" ] || { echo "refusing to overwrite $out" >&2; exit 1; }
tmp=$(mktemp -d "${TMPDIR:-/tmp}/pair-solvers.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
"$here/build-results.sh" "$tmp"
export MAKOTO_SCALE_RESULTS="$tmp/scale_results"
# Only validated decimal words, one argument per selection.
# shellcheck disable=SC2086
"$MAKOTO_SCALE_RESULTS" 7 "$repeats" "$scaled" "${budget:-1024}" "$nd" "$nf" "$ni" \
    $dimensions $functions $instances > "$tmp/plan" || usage 2 >&2
sh "$here/coco/run.sh" --observe "$tmp" "$previous" "$runtime" "$workers" "$out" "$current"
