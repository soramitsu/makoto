#!/bin/sh
# Compare the files that a generator wrote with the stored digests.
#   compare.sh KIND FOLDER
# KIND is control, data, full, static, goals or a family of calls. generated.txt
# has a line for each folder that the generator of a kind fills: the kind, the
# folder and one digest for the names and bytes of all files in it. Lean reads
# nothing else from a generator. The digests were taken from runs whose reports
# have the pinned digests.
set -eu
export LC_ALL=C
[ "$#" = 2 ] || { echo 'usage: compare.sh KIND FOLDER' >&2; exit 2; }
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
kind=$1 work=$2 folders=0 changes=0
while read -r name folder digest; do
    [ "$name" = "$kind" ] || continue
    found=$( (cd "$work/$folder" && shasum -a 256 -- *) | shasum -a 256 | cut -d' ' -f1)
    if [ "$found" != "$digest" ]; then
        echo "The files of $kind in $folder are not the stored ones: $found" >&2
        exit 1
    fi
    folders=$((folders + 1))
    case $folder in changed/*) changes=$((changes + 1));; esac
done <"$here/generated.txt"
[ "$folders" -gt 0 ] || { echo "generated.txt has no $kind" >&2; exit 1; }
# A folder of a changed generator without a digest is an error too.
present=0
if [ -d "$work/changed" ]; then present=$(find "$work/changed" -mindepth 1 -maxdepth 1 | wc -l); fi
if [ "$present" -ne "$changes" ]; then
    echo "$kind has $((present)) changed generators, and generated.txt $changes" >&2
    exit 1
fi
echo "The files of $kind in $folders folders are the stored ones."
