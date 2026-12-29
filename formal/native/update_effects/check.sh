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
tmp=$(mktemp -d "${TMPDIR:-/tmp}/update.XXXXXXXX")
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
tool=${MAKOTO_UPDATE_EFFECTS:-$(build update_effects)}
tables=${MAKOTO_CORE_TABLES:-$(build core_tables)}
"$tool" fragment "$tmp/core" >"$tmp/fragment"
"$tables" digest-no-spans "$tmp/core" "$tmp/fragment" >"$tmp/digest"
"$reader" ranges "$tmp/program" "$tmp/core" >"$tmp/ranges"
"$reader" index "$tmp/program" >"$tmp/index"
"$reader" linkage "$tmp/program" >"$tmp/linkage"
"$tool" compare "$tmp/core" "$tmp/digest" "$tmp/program" "$tmp/ranges" "$tmp/index" "$tmp/linkage" >"$tmp/packet"
mkdir "$tmp/replay"
cp "$here/../ShaUpdate.lean" "$tmp/replay/"
(
    cd "$here/../../lean"
    export LEAN_PATH="$tmp/replay"
    lean -DwarningAsError=true -R "$LEAN_PATH" -o "$LEAN_PATH/ShaUpdate.olean" "$LEAN_PATH/ShaUpdate.lean"
    leanchecker ShaUpdate
) >&2
mkdir -p -- "$3"
cp -- "$tmp/replay/ShaUpdate.olean" "$3/"
cat "$tmp/packet"
