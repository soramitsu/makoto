#!/bin/sh
# Only the pinned compiler invocation and process setup run here.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
usage() {
    echo "usage: $0 --packet DIR --arm DIR --out NEW_DIR --gmp DIR [--clang FILE]"
}
invalid() { usage >&2; exit 2; }
packet='' arm='' out='' gmp='' clang=/usr/bin/clang
while [ "$#" -gt 0 ]; do
    case "$1" in
        -h|--help) usage; exit 0 ;;
        --packet|--arm|--out|--gmp|--clang)
            test "$#" -ge 2 || invalid
            opt=$1 value=$2
            shift 2 ;;
        --packet=*|--arm=*|--out=*|--gmp=*|--clang=*)
            opt=${1%%=*} value=${1#*=}
            shift ;;
        *) invalid ;;
    esac
    test -n "$value" || invalid
    case "$opt" in
        --packet) packet=$value ;;
        --arm) arm=$value ;;
        --out) out=$value ;;
        --gmp) gmp=$value ;;
        --clang) clang=$value ;;
    esac
done
test -n "$packet" && test -n "$arm" && test -n "$out" && test -n "$gmp" || invalid
case "$out" in /*) ;; *) out=$PWD/$out ;; esac
case "$gmp" in /*) ;; *) gmp=$PWD/$gmp ;; esac
case "$clang" in /*) ;; *) clang=$PWD/$clang ;; esac
mkdir "$out"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [ -z "${SAIL_LIBRARY:-}" ]; then
    cp -R "$here/sail_library/src" "$here/sail_library/Kamotsu.toml" "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    SAIL_LIBRARY=$work/target/debug/sail_library
fi
export SAIL_LIBRARY
sh "$here/sail_library/stage.sh" "$packet/inputs/releases/sail-0.19.tbz" "$out/lib" >"$work/library.json"
for kind in fixed no-fold stock; do
    case "$kind" in
        stock) source=$packet/toolchain/arm-v9.4-a/armv9.c ;;
        *) source=$arm/compiler/$kind/arm-v9.4-a/c/armv9.c ;;
    esac
    folder=$out/$kind
    mkdir "$folder"
    "$SAIL_LIBRARY" stage "$kind" "$out/lib" "$source" "$folder"
    (cd "$folder" && "$clang" -I "$gmp/include" -DHAVE_SETCONFIG \
        -O0 -w -Dmain=armv9main -c armv9.c)
    "$SAIL_LIBRARY" verify "$kind" "$folder/armv9.o"
done
