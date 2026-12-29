#!/bin/sh
# Compare Core and linked ARM64, then replay each generated equality.
set -eu
export LC_ALL=C
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
usage() { echo 'usage: check.sh IMAGE CORE OUT'; }
case ${1-} in -h|--help) usage; exit 0 ;; esac
[ "$#" = 3 ] || { usage >&2; exit 2; }
tmp=$(mktemp -d "${TMPDIR:-/tmp}/compression.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' INT HUP TERM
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
compare=${MAKOTO_COMPRESSION:-$(build compression)}
"$reader" index "$tmp/program" > "$tmp/index"
"$reader" ranges "$tmp/program" "$tmp/core" > "$tmp/ranges"
"$compare" "$tmp/program" "$tmp/core" "$tmp/index" "$tmp/ranges" > "$tmp/packet"
mkdir "$tmp/replay"
{
    cat "$here/Prelude.lean.inc" "$here/../core_axioms.lean.inc"
    printf '\n'
    tail -n +2 "$tmp/packet"
} > "$tmp/replay/Compression.lean"
(
    cd "$here/../../lean"
    export LEAN_PATH="$tmp/replay"
    lean -DwarningAsError=true -R "$LEAN_PATH" -o "$LEAN_PATH/Compression.olean" "$LEAN_PATH/Compression.lean"
    leanchecker Compression
) >&2
mkdir -p -- "$3"
cp -- "$tmp/replay/Compression.lean" "$tmp/replay/Compression.olean" "$3/"
head -n 1 "$tmp/packet"
