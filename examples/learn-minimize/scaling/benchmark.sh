#!/bin/sh
# The Makoto executable specifies the warmup, cases, budgets and solver
# order. A second Makoto program scores each raw case and emits its CSV.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
out="" workers=1 scaled=0 kamotsu=${KAMOTSU:-kamotsu}
dimensions=20,40,80,160,320,640
functions=1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24
instances=11,12,13,14,15
usage() {
    echo "usage: $0 --out FILE [--workers N] [--scaled] [--dimensions D ...] [--functions F ...] [--instances I ...] [--kamotsu PATH]"
    exit "$1"
}
while [ "$#" -gt 0 ]; do
    option=$1
    shift
    case $option in
        --help|-h) usage 0 ;;
        --scaled) scaled=1 ;;
        --out|--workers|--kamotsu)
            [ "$#" -gt 0 ] || usage 2 >&2
            case $option in
                --out) out=$1 ;;
                --workers) workers=$1 ;;
                --kamotsu) kamotsu=$1 ;;
            esac
            shift ;;
        --dimensions|--functions|--instances)
            list=
            while [ "$#" -gt 0 ]; do
                case $1 in --*) break ;; ''|*[!0-9]*) usage 2 >&2 ;; esac
                list=$list${list:+,}$1
                shift
            done
            [ -n "$list" ] || usage 2 >&2
            case $option in
                --dimensions) dimensions=$list ;;
                --functions) functions=$list ;;
                --instances) instances=$list ;;
            esac ;;
        *) usage 2 >&2 ;;
    esac
done
case $workers in ''|*[!0-9]*) usage 2 >&2 ;; esac
[ "$workers" -gt 0 ] && [ -n "$out" ] || usage 2 >&2
[ ! -e "$out" ] && [ ! -L "$out" ] || { echo "refusing to overwrite $out" >&2; exit 1; }
tmp=$(mktemp -d "${TMPDIR:-/tmp}/scaling.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cp -R "$here/bench/src" "$here/bench/Kamotsu.toml" "$tmp/"
"$kamotsu" --package "$tmp" build
driver=$tmp/target/debug/scaling
"$driver" "$scaled" "$dimensions" "$functions" "$instances" > "$tmp/plan" || usage 2 >&2
"$here/build-results.sh" "$tmp" "$kamotsu"
source_dir=$here/../../../crates/makoto-learn/src
for file in "$source_dir/minimize.rs" "$source_dir"/minimize/*.rs "$here/bridge.rs"; do
    [ "${file##*/}" = tests.rs ] && continue
    digest=$("$tmp/scale_results" 3 "$file")
    printf '%s SHA-256 %s\n' "${file##*/}" "$digest"
done
rustc --edition=2021 --crate-type=cdylib -O "$here/bridge.rs" -o "$tmp/learn.so"
runtime=normal
if [ "${RETRACED:-0}" = 1 ]; then runtime=retraced; fi
sh "$here/coco/run.sh" --all "$tmp" "$tmp/learn.so" "$runtime" "$workers" "$out" "$kamotsu"
