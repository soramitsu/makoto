#!/bin/sh
# Replay archived costs up to the first changed point. A divergent input
# must be evaluated live by both solvers in the corresponding --replay.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
. "$here/trace/build.sh"
previous='' out='' cache='' study=reconsider
usage='usage: reconsider_paths.sh --previous SOURCE --out FILE [--cache DIR] [--study NAME]'
case ${1:-} in
    -h|--help)
        echo "$usage"
        echo 'Studies include reconsider, range14, horizon5, trough7, bend8 and ridge6.'
        echo 'Cache entries are D_I.npy vectors of measured little-endian binary64 costs.'
        exit 0 ;;
esac
while [ "$#" -gt 1 ]; do
    case $1 in
        --previous) previous=$2 ;;
        --out) out=$2 ;;
        --cache) cache=$2 ;;
        --study) study=$2 ;;
        *) exit 2 ;;
    esac
    shift 2
done
[ "$#" -eq 0 ] && [ -n "$previous" ] && [ -n "$out" ] ||
    { echo "$usage" >&2; exit 2; }
case $study in reconsider|range14|horizon5|trough7|bend8|ridge6) ;; *) exit 2 ;; esac
trace_build
"$here/study.sh" "$study" --reference > "$tmp/rows"
for version in previous current; do
    source=$source_dir
    if [ "$version" = previous ]; then source=$previous; fi
    coco_stage "$source" "$tmp/$version"
    for item in "$tmp/$version/minimize.rs" "$tmp/$version"/minimize/*.rs; do
        [ -f "$item" ] || continue
        hash=$(shasum -a 256 < "$item")
        printf '%s %s %s\n' "$version" "${item#"$tmp/$version"/}" "${hash%% *}"
    done
done
cp "$here/reconsider/path.rs" "$tmp/path.rs"
(cd "$tmp"; rustc -O --edition=2021 path.rs)
reserve "$out"
if [ -n "$cache" ]; then
    mkdir "$tmp/cache"
    # The native reader uses regular files relative to the private job.
    # Request only the two problem dimensions and avoid absolute glob paths.
    (cd "$cache"; cp 320_*.npy 640_*.npy "$tmp/cache/")
    (cd "$tmp"; "$driver" 7 > stream)
else
    coco_compile "$here" "$tmp" "$kamotsu"
    coco_solver "$here" "$tmp" capture "$previous"
    (cd "$tmp"; "$driver" 5 > ./jobs
     ./coco-record values "$tmp/capture/learn.so" < ./jobs > ./values
     "$driver" 6 > stream)
fi
(cd "$tmp"; ./path < stream > changes; "$driver" 8) > "$out"
