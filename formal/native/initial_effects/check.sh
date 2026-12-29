#!/bin/sh
# Use one snapshot for the reader and both independent observations.
set -eu
export LC_ALL=C
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
usage() {
    echo 'usage: check.sh IMAGE CORE OUT'
}
case ${1-} in
    -h|--help) usage; exit 0 ;;
    *) [ "$#" = 3 ] || { usage >&2; exit 2; } ;;
esac
tmp=$(mktemp -d "${TMPDIR:-/tmp}/initial.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
tmp=$(CDPATH='' cd -- "$tmp" && pwd)
cp -- "$1" "$tmp/program"
cp -- "$2" "$tmp/core"
build() {
    mkdir "$tmp/$1"
    cp -R "$here/../$1/Kamotsu.toml" "$here/../$1/src" "$tmp/$1/"
    "${KAMOTSU:-kamotsu}" --package "$tmp/$1" build >&2
    echo "$tmp/$1/target/debug/$1"
}
reader=${MAKOTO_IMAGE_READER:-$(build image)}
tool=${MAKOTO_INITIAL_EFFECTS:-$(build initial_effects)}
"$reader" ranges "$tmp/program" "$tmp/core" >"$tmp/ranges"
"$reader" index "$tmp/program" >"$tmp/index"
"$tool" compare "$tmp/program" "$tmp/core" "$tmp/ranges" "$tmp/index" >"$tmp/packet"
mkdir "$tmp/replay"
tail -n +2 "$tmp/packet" >"$tmp/replay/ShaInitial.lean"
(
    cd "$here/../../lean"
    export LEAN_PATH="$tmp/replay"
    lean -DwarningAsError=true -R "$LEAN_PATH" -o "$LEAN_PATH/ShaInitial.olean" "$LEAN_PATH/ShaInitial.lean"
    leanchecker ShaInitial
) >&2
mkdir -p -- "$3"
cp -- "$tmp/replay/ShaInitial.lean" "$tmp/replay/ShaInitial.olean" "$3/"
head -n 1 "$tmp/packet"
