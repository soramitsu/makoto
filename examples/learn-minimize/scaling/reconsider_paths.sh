#!/bin/sh
# Compare consecutive Makoto policies using costs from the previous solver.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
if [ -d "$here/archives" ]; then here=$(cd "$here/archives" && pwd -P); fi
root=$(cd "$here/../../.." && pwd -P)
seed=${MAKOTO_SEED:-$root/target/toolchain/makoto-seed}
previous='' out='' cache='' study=reconsider sample=0
usage() {
    echo 'usage: reconsider_paths.sh --previous POLICY --out FILE [--cache DIR] [--study NAME] [--check-sample]'
    echo 'Policies in order are crossing, reconsider, range14, horizon5, trough7, bend8 and ridge6.'
    echo 'Cache entries are D_I.npy vectors of measured little-endian binary64 costs.'
    echo 'Use --check-sample to compare all changed cases and one unchanged case per dimension to the archive.'
    exit "$1"
}
while [ "$#" -gt 0 ]; do
    case $1 in
        --previous) previous=${2:?missing previous policy}; shift ;;
        --out) out=${2:?missing output file}; shift ;;
        --cache) cache=${2:?missing cache directory}; shift ;;
        --study) study=${2:?missing study}; shift ;;
        --check-sample) sample=1 ;;
        -h|--help) usage 0 ;;
        *) usage 2 >&2 ;;
    esac
    shift
done
[ -n "$previous" ] && [ -n "$out" ] || usage 2 >&2
case $study in reconsider|range14|horizon5|trough7|bend8|ridge6) ;; *) usage 2 >&2 ;; esac
old=$(sh "$here/historical.sh" revision "$previous")
new=$(sh "$here/historical.sh" revision "$study")
[ "$((old+1))" = "$new" ] || { echo "expected the predecessor of $study" >&2; exit 2; }
[ ! -e "$out" ] && [ ! -L "$out" ] || { echo "refusing to overwrite $out" >&2; exit 1; }
if [ -n "$cache" ]; then cache=$(CDPATH='' cd "$cache" && pwd -P); fi

tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-paths.XXXXXXXX")
tmp=$(CDPATH='' cd "$tmp" && pwd -P)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
sh "$here/historical.sh" traces "$tmp/traces"
sh "$here/historical.sh" path "$tmp/path"
driver=${MAKOTO_SCALE_TRACE:-$tmp/traces}
case $driver in /*) ;; *) driver=$PWD/$driver ;; esac
STUDY_DRIVER=${STUDY_DRIVER:-$tmp/traces} "$here/study.sh" "$study" --reference > "$tmp/reference"
if [ "$sample" = 1 ]; then
    # Only the keys select the jobs. Verdicts and hashes stay outside the
    # measurement and comparison processes until the final byte comparison.
    gzip -dc "$here/$study/paths.csv.gz" > "$tmp/archive"
    awk -F, 'NR == 1 || $5 > 0 || !control[$1]++' "$tmp/archive" > "$tmp/expected"
    awk -F, 'NR == FNR {keep[$1,$2]=1; next} FNR == 1 || keep[$1,$3]' \
        "$tmp/expected" "$tmp/reference" > "$tmp/rows"
else
    mv "$tmp/reference" "$tmp/rows"
fi
if [ -n "$cache" ]; then
    # The reader constructs numeric file names and bounds each read.
    ln -s "$cache" "$tmp/cache"
    (cd "$tmp"; "$driver" 7 > stream)
else
    . "$here/coco/build.sh"
    coco_compile "$here" "$tmp"
    sh "$here/coco/solver.sh" "$seed" "$tmp/capture.so" "$previous"
    (cd "$tmp"; "$driver" 5 > jobs
     ./coco-record values "$tmp/capture.so" < jobs > values
     "$driver" 6 > stream)
fi
(cd "$tmp"; ./path "$old" "$new" < stream > changes; "$driver" 8 > report)
if [ "$sample" = 1 ]; then cmp "$tmp/expected" "$tmp/report"; fi
(set -C; cat "$tmp/report" > "$out")
