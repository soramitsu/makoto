#!/bin/sh
# The same Makoto schedule drives the callback host and validates its
# raw observations, including warmup pairs and the signed stop_at result.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
if [ -d "$here/archives" ]; then here=$(CDPATH='' cd "$here/archives" && pwd -P); fi
seed=${MAKOTO_SEED:-$here/../../../target/toolchain/makoto-seed}
study=plateau instance=0 budget=1024 pairs=16 previous='' out='' archive=''
current=''
usage() {
    echo "usage: $0 --previous POLICY --out FILE [--current POLICY] [--study NAME] [--instance N] [--budget 1-1024] [--pairs EVEN]"
    echo "       $0 --archive FILE[.gz] [--study NAME] [--instance N] [--budget 1-1024] [--pairs EVEN]"
    exit "$1"
}
while [ "$#" -gt 0 ]; do
    case $1 in --help|-h) usage 0 ;; esac
    [ "$#" -ge 2 ] || usage 2 >&2
    case $1 in
        --study) study=$2 ;;
        --instance) instance=$2; [ "$instance" -gt 0 ] || usage 2 >&2 ;;
        --budget) budget=$2 ;;
        --pairs) pairs=$2 ;;
        --previous) previous=$2 ;;
        --archive) archive=$2 ;;
        --current) current=$2 ;;
        --out) out=$2 ;;
        --kamotsu) echo "using the self-hosted MAKOTO_SEED, ignoring --kamotsu" >&2 ;;
        *) usage 2 >&2 ;;
    esac
    shift 2
done
if [ -n "$archive" ]; then
    [ -z "$out" ] && [ -z "$previous" ] && [ -z "$current" ] || usage 2 >&2
    folder=$(dirname "$archive")
else
    [ -n "$out" ] && [ -n "$previous" ] || usage 2 >&2
    if [ -e "$out" ] || [ -L "$out" ]; then echo "refusing to overwrite $out" >&2; exit 1; fi
    # The replay rows belong to a particular adjacent pair. Check both
    # policies before the callback host can report a mislabeled trial.
    current=${current:-$study}
    revision=$(sh "$here/historical.sh" revision "$study")
    prior=$(sh "$here/historical.sh" revision "$previous")
    next=$(sh "$here/historical.sh" revision "$current")
    if [ "$prior" -ne "$((revision-1))" ] || [ "$next" -ne "$revision" ]; then
        echo "unexpected solver pair for $study" >&2
        exit 2
    fi
    folder=$(dirname "$out")
fi
tmp=$(mktemp -d "${TMPDIR:-/tmp}/target-time.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
for d in 320 640; do
    source=$folder/replay$d.csv
    if [ -f "$source" ]; then cp "$source" "$tmp/$d.csv"
    elif [ -f "$source.gz" ]; then gzip -cd < "$source.gz" > "$tmp/$d.csv"
    else : > "$tmp/$d.csv"; fi
done
sh "$here/timing/build.sh" "$tmp"
driver=$tmp/target/debug/target_time
set -- "$study" "$instance" "$budget" "$pairs" "$tmp/320.csv" "$tmp/640.csv"
if [ -n "$archive" ]; then
    case $archive in
        *.gz) gzip -cd < "$archive" > "$tmp/archive"; archive="$tmp/archive" ;;
    esac
    "$driver" 2 "$@" "$archive" > "$tmp/report"
    cat "$tmp/report"
    exit 0
fi
"$driver" 0 "$@" > "$tmp/plan"
. "$here/coco/build.sh"
coco_compile "$here" "$tmp"
sh "$here/coco/solver.sh" "$seed" "$tmp/previous.so" "$previous"
sh "$here/coco/solver.sh" "$seed" "$tmp/current.so" "$current"
"$tmp/coco-record" target "$tmp/previous.so" "$tmp/current.so" < "$tmp/plan" > "$tmp/observations"
"$driver" 1 "$@" < "$tmp/observations" > "$tmp/verified"
(set -C; cat "$tmp/verified" > "$out")
awk -F, '$3 == 1 {print $1, $2, "complete"}' "$tmp/verified"
