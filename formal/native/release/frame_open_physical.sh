#!/bin/sh
# Join the signed frame reader and the loadable CRC theorem.
set -eu
umask 077
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
pin=$(CDPATH='' cd "$here/../.." && pwd -P)/lean
usage() { echo 'usage: frame_open_physical.sh FRAME FULL_CRC IMAGE OUT'; }
case ${1:-} in -h|--help) usage; exit 0 ;; esac
[ "$#" -eq 4 ] || { usage >&2; exit 2; }
for input in "$1" "$2" "$3"; do
    [ -f "$input" ] || { echo "missing reader input $input" >&2; exit 1; }
done
parent=$(CDPATH='' cd -- "$(dirname "$1")" && pwd -P)
rollup=$(CDPATH='' cd -- "$(dirname "$2")" && pwd -P)
frame_file=$parent/$(basename "$1")
full_file=$rollup/$(basename "$2")
mkdir -p "$4"
out=$(CDPATH='' cd -- "$4" && pwd -P)
receipt=frame-open-physical.json
[ ! -d "$out/$receipt" ] || exit 1
tmp=$(mktemp -d "$out/.checking-XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
build() {
    label=${1##*/}
    mkdir "$tmp/$label"
    cp -R "$here/$1/Kamotsu.toml" "$here/$1/src" "$tmp/$label/"
    "${KAMOTSU:-kamotsu}" --package "$tmp/$label" build >&2
    echo "$tmp/$label/target/debug/$label"
}
checker=${MAKOTO_OPEN_READER:-$(build open_reader)}
reader=${MAKOTO_IMAGE_READER:-$(build ../image)}
work=$tmp/work
stage=$tmp/proofs-${tmp##*-}
mkdir "$work" "$stage"
cp "$frame_file" "$work/frame"
cp "$full_file" "$work/crc"
cp "$3" "$work/image"
validate() {
    "$checker" archive crc "$rollup" "${full_file##*/}" >/dev/null || return 1
    "$checker" archive frame "$parent" "${frame_file##*/}"
}
generation=$(validate)
frame=$parent/$generation
"$reader" compare "$frame/inputs/image" "$work/image" > "$work/packaging"
engine=$here/frame_success_imports.py
"${PYTHON:-python3}" -IB "$engine" --reader-observations "$frame" "$work/image" "$work"
set -- "$work" "$frame" "$here" "$pin" "$work/image" "$full_file"
"$checker" plan "$@" > "$work/plan"
"${PYTHON:-python3}" -IB "$engine" --reader-replay "$full_file" "$work" "$stage"
"$checker" report "$@" "$frame_file" "$stage" > "$tmp/$receipt"
cmp "$frame_file" "$work/frame"
cmp "$full_file" "$work/crc"
[ "$generation" = "$(validate)" ] || exit 1
cp "$tmp/$receipt" "$stage/$receipt"
[ ! -e "$out/${stage##*/}" ] || exit 1
mv "$stage" "$out/"
mv -f "$tmp/$receipt" "$out/$receipt"
echo Norito.Release.OpenPhysical.returned
