#!/bin/sh
# Use one snapshot for the reader and both independent observations.
set -eu
export LC_ALL=C
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
usage() {
    echo 'usage: check.sh [--digest] IMAGE CORE OUT'
    echo '       check.sh --tests IMAGE CORE AVAILABLE.json OUT'
}
mode=final
case ${1-} in
    -h|--help) usage; exit 0 ;;
    --digest) [ "$#" = 4 ] || { usage >&2; exit 2; }; mode=digest; shift ;;
    --tests) [ "$#" = 5 ] || { usage >&2; exit 2; }; mode=fixture; shift ;;
    *) [ "$#" = 3 ] || { usage >&2; exit 2; } ;;
esac
tmp=$(mktemp -d "${TMPDIR:-/tmp}/sha-wrappers.XXXXXXXX")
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
tool=${MAKOTO_SHA_WRAPPERS:-$(build sha_wrappers)}
"$reader" ranges "$tmp/program" "$tmp/core" >"$tmp/ranges"
"$reader" index "$tmp/program" >"$tmp/index"
"$reader" linkage "$tmp/program" >"$tmp/linkage"
mkdir "$tmp/replay"
if [ "$mode" = fixture ]; then
    cp -- "$3" "$tmp/available"
    output=$4
    module=ShaTests
    "$tool" fixture-compare "$tmp/program" "$tmp/index" "$tmp/linkage" "$tmp/core" "$tmp/ranges" "$tmp/available" >"$tmp/packet"
else
    tables=${MAKOTO_CORE_TABLES:-$(build core_tables)}
    output=$3
    "$tool" "$mode-fragment" "$tmp/core" >"$tmp/fragment"
    "$tables" digest-no-spans "$tmp/core" "$tmp/fragment" >"$tmp/digest"
    if [ "$mode" = digest ]; then
        module=ShaDigest
        initial=${MAKOTO_INITIAL_EFFECTS:-$(build initial_effects)}
        "$initial" baselines "$tmp/core" >"$tmp/baselines"
        "$tool" digest-compare "$tmp/program" "$tmp/index" "$tmp/linkage" "$tmp/core" "$tmp/ranges" "$tmp/baselines" "$tmp/digest" >"$tmp/packet"
    else
        module=ShaFinal
        "$tool" final-compare "$tmp/program" "$tmp/index" "$tmp/linkage" "$tmp/core" "$tmp/ranges" "$tmp/digest" >"$tmp/packet"
    fi
fi
tail -n +2 "$tmp/packet" >"$tmp/replay/$module.lean"
(
    cd "$here/../../lean"
    export LEAN_PATH="$tmp/replay"
    if [ "$mode" = fixture ]; then
        lean -DwarningAsError=true -R "$here/.." -o "$LEAN_PATH/PrivateWrites.olean" "$here/../PrivateWrites.lean"
    elif [ "$mode" = digest ]; then
        # Standalone replay uses the same proof source as update_effects.
        lean -DwarningAsError=true -R "$here/.." -o "$LEAN_PATH/ShaUpdate.olean" "$here/../ShaUpdate.lean"
        leanchecker ShaUpdate
    fi
    lean -DwarningAsError=true -R "$LEAN_PATH" -o "$LEAN_PATH/$module.olean" "$LEAN_PATH/$module.lean"
    leanchecker "$module"
) >&2
mkdir -p -- "$output"
cp -- "$tmp/replay/$module.lean" "$tmp/replay/$module.olean" "$output/"
if [ "$mode" = fixture ]; then cp -- "$tmp/replay/PrivateWrites.olean" "$output/"; fi
head -n 1 "$tmp/packet"
