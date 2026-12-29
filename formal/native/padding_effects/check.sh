#!/bin/sh
# Use one snapshot for the reader and both independent observations.
# --emit keeps the changed instruction bytes for the Lean counterexamples.
set -eu
export LC_ALL=C
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
usage() {
    echo 'usage: check.sh IMAGE CORE OUT'
    echo '       check.sh --emit IMAGE CORE'
}
case ${1-} in
    -h|--help) usage; exit 0 ;;
    --emit) mode=observe; shift; [ "$#" = 2 ] || { usage >&2; exit 2; } ;;
    *) mode=compare; [ "$#" = 3 ] || { usage >&2; exit 2; } ;;
esac
tmp=$(mktemp -d "${TMPDIR:-/tmp}/padding.XXXXXXXX")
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
tool=${MAKOTO_PADDING_EFFECTS:-$(build padding_effects)}
"$reader" ranges "$tmp/program" "$tmp/core" >"$tmp/ranges"
"$reader" linkage "$tmp/program" >"$tmp/linkage"
"$tool" "$mode" "$tmp/program" "$tmp/core" "$tmp/ranges" "$tmp/linkage" >"$tmp/packet"
if [ "$mode" = observe ]; then
    goals=${MAKOTO_PADDING_GOALS:-$(build padding_goals)}
    "$goals" "$tmp/packet"
    exit
fi
mkdir "$tmp/replay"
tail -n +2 "$tmp/packet" >"$tmp/replay/ShaPadding.lean"
(
    cd "$here/../../lean"
    export LEAN_PATH="$tmp/replay"
    lean -DwarningAsError=true -R "$LEAN_PATH" -o "$LEAN_PATH/ShaPadding.olean" "$LEAN_PATH/ShaPadding.lean"
    leanchecker ShaPadding
) >&2
mkdir -p -- "$3"
cp -- "$tmp/replay/ShaPadding.lean" "$tmp/replay/ShaPadding.olean" "$3/"
head -n 1 "$tmp/packet"
