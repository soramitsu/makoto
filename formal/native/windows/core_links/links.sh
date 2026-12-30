#!/bin/sh
# Stage only digest-checked Core exports. Regenerate all proof sources
# from this checkout in a private directory before comparing either target.
set -eu
umask 077
here=$(CDPATH='' cd -- "$(dirname "$0")/.." && pwd -P)
root=$(CDPATH='' cd -- "$here/../../.." && pwd -P)
links=${MAKOTO_CORE_LINKS:-$here/core_links/target/debug/core_links}
projection=${MAKOTO_PROJECTION:-$here/projection/target/debug/projection}
sources=${MAKOTO_CORE_SOURCES:-$here/core_sources/target/debug/core_sources}
writers=${MAKOTO_WRITE_SOURCES:-$here/write_sources/target/debug/write_sources}
case "$#:${1:-}" in
    4:export|4:check|4:assemble) ;;
    *) echo "usage: $0 export COMPILER ARCHIVE ENTRIES | check ARCHIVE ENTRIES PEER | assemble ARCHIVE ENTRIES EXPECTED" >&2; exit 2 ;;
esac
mode=$1
if [ "$mode" = export ]; then
    compiler=$2 archive=$3 entries=$4
    case $compiler in /*) ;; *) compiler=$PWD/$compiler ;; esac
    test ! -e "$archive/core" && test ! -L "$archive/core" || exit 1
    tmp=$(mktemp -d "$archive/.export.XXXXXXXX")
    expected=$tmp
else
    archive=$2 entries=$3
    tmp=$(mktemp -d)
    if [ "$mode" = check ]; then expected=$tmp; else expected=$4; fi
fi
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$mode" = assemble ]; then mkdir "$expected"; fi
mkdir "$expected/core"
for model in reader writer; do
    if [ "$model" = reader ]; then
        packages=$here/fixtures folder=diagnostics module=CorePrograms
    else
        packages=$root/examples folder=writes module=WriterPrograms
    fi
    "$projection" --plan "$model" >"$expected/$model"
    jq -er '.names[]' "$expected/$model" >"$tmp/names"
    if [ "$mode" != export ]; then
        mkdir "$expected/$folder"
        "$projection" --programs "$model" "$entries" "$archive/core" >"$expected/$folder/$module.lean"
    fi
    while IFS= read -r name; do
        stem=$("$links" title "$name")
        package=$packages/$name
        raw=$expected/core/$name.json
        if [ "$mode" = export ]; then
            (cd "$package" && PATH='' KAMOTSU_EVIDENCE_CACHE=off "$compiler" emit-core "$package" </dev/null) >"$tmp/emitted"
            "$projection" --emitted "$name" "$entries" "$tmp/emitted" >"$raw"
            continue
        fi
        "$projection" --read "$name" "$entries" "$archive/core" >"$raw"
        "$links" request "$name" "$package" >"$tmp/request"
        "$sources" "$tmp/request" "$raw" "$here/core_sources/Contract.lean.in" "$here/core_sources/Release.lean.in" \
            >"$expected/$folder/${stem}Release.lean"
        if [ "$model" = writer ]; then
            "$links" writer "$name" >"$tmp/request"
            "$writers" "$tmp/request" >"$tmp/packet"
            "$links" decode "$tmp/packet" >"$expected/$folder/${stem}Source.lean"
        fi
    done <"$tmp/names"
done
if [ "$mode" = export ]; then
    mv "$expected/core" "$archive/core"
elif [ "$mode" = check ]; then
    "$links" validate "$archive" "$expected" "$4"
fi
