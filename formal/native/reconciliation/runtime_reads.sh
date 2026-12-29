#!/bin/sh
# Isolate local compiler processes. Archive replay runs no saved program.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
usage() {
    echo "usage: $0 --packet DIR (--archive DIR | --out NEW_DIR --stock FILE --plugins DIR --fixed DIR --fixed-plugins DIR --z3 FILE --gmp DIR)"
}
invalid() { usage >&2; exit 2; }
packet='' archive='' out='' stock='' plugins='' fixed='' fixed_plugins='' z3='' gmp=''
while [ "$#" -gt 0 ]; do
    case "$1" in
        -h|--help) usage; exit 0 ;;
        --*=*) opt=${1%%=*}; val=${1#*=}; shift ;;
        --*) test "$#" -ge 2 || invalid; opt=$1; val=$2; shift 2 ;;
        *) invalid ;;
    esac
    test -n "$val" || invalid
    case "$opt" in
        --packet) packet=$val ;;
        --out) out=$val ;;
        --archive) archive=$val ;;
        --stock) stock=$val ;;
        --plugins) plugins=$val ;;
        --fixed) fixed=$val ;;
        --fixed-plugins) fixed_plugins=$val ;;
        --z3) z3=$val ;;
        --gmp) gmp=$val ;;
        *) invalid ;;
    esac
done
test -n "$packet" || invalid
if [ -n "$out" ]; then
    test -z "$archive" && test -n "$stock" && test -n "$plugins" &&
        test -n "$fixed" && test -n "$fixed_plugins" && test -n "$z3" && test -n "$gmp" || invalid
    mkdir -- "$out"
else
    test -n "$archive" || invalid
fi

work=$(mktemp -d)
work=$(CDPATH='' cd -- "$work" && pwd -P)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
reader() {
    mkdir "$work/$1"
    cp -R "$here/$1/src" "$here/$1/Kamotsu.toml" "$work/$1/"
    "${KAMOTSU:-kamotsu}" --package "$work/$1" build >&2
    printf '%s\n' "$work/$1/target/debug/$1"
}
if [ -z "${RUNTIME_READS:-}" ]; then RUNTIME_READS=$(reader runtime_reads); fi
if [ -z "${SAIL_LIBRARY:-}" ]; then SAIL_LIBRARY=$(reader sail_library); fi

# Only unpack a private copy checked by the release reader. The library
# mode also authenticates the entire decompressed archive before tar.
"$SAIL_LIBRARY" authenticate "$packet/inputs/releases/sail-0.19.tbz" "$work/source.tbz"
unset BZIP BZIP2
bzip2 -dc <"$work/source.tbz" >"$work/source.tar"
"$SAIL_LIBRARY" library "$work/source.tar" "$work/lib" >"$work/release.json"
mkdir "$work/original"
tar -xf "$work/source.tar" -C "$work/original" --strip-components=1 \
    sail-0.19/src/lib/constant_fold.ml sail-0.19/src/lib/jib_compile.ml
cp -R "$work/original" "$work/source"
"$RUNTIME_READS" patch "$here/sail-runtime-reads.patch" >"$work/patch"
(cd "$work/source" && GIT_CEILING_DIRECTORIES="$work" git apply --whitespace=error - <"$work/patch")
if [ -n "$archive" ]; then
    "$RUNTIME_READS" inputs "$work" "$here" "$work/source" >"$work/inputs.json"
    "$RUNTIME_READS" archive "$work" "$archive"
    exit 0
fi

if [ -z "${SAIL_GENERATION:-}" ]; then SAIL_GENERATION=$(reader sail_generation); fi
"$RUNTIME_READS" inputs "$work" "$here" "$fixed" >"$work/inputs.json"
stock=$(realpath "$stock")
patched=$(realpath "$fixed/_build/default/src/bin/sail.exe")
z3=$(realpath "$z3")
gmp=$(realpath "$gmp")
lib=$work/lib
for mode in stock stock-no-fold fixed fixed-no-fold; do
    case "$mode" in
        stock*) tool=$stock; directory=$plugins ;;
        fixed*) tool=$patched; directory=$fixed_plugins ;;
    esac
    dir=$work/$mode
    mkdir "$dir"
    mkdir "$dir/tools" "$dir/plugins" "$dir/home" "$dir/tmp" "$dir/manifest"
    cp "$here/RuntimeReads.sail" "$dir/"
    ln -s "$z3" "$dir/tools/z3"
    paths=$dir/manifest/tools
    printf '%s\000' "$tool" "$z3" >"$paths"
    for kind in c coq doc latex lean lem ocaml output smt sv; do
        name=sail_plugin_$kind.cmxs
        plugin=$(realpath "$directory/$name")
        ln -s "$plugin" "$dir/plugins/$name"
        printf '%s\000' "$plugin" >>"$paths"
    done
    "$SAIL_GENERATION" tools "$dir/manifest" >"$dir/tools.json"
    flags=$("$RUNTIME_READS" flags "$mode")
    (
        cd "$dir"
        # Only allow word splitting of the checked, fixed compiler flags.
        set -f
        # shellcheck disable=SC2086
        env -i PATH="$dir/tools:/bin:/usr/bin" HOME="$dir/home" TMPDIR="$dir/tmp" \
            SAIL_DIR="$work" SAIL_PLUGIN_DIR="$dir/plugins" LC_ALL=C \
            "$tool" $flags RuntimeReads.sail -o output
        for level in O0 O2; do
            clang "-$level" -w -I. -I "$lib" -I "$gmp/include" '-DMODEL="output.c"' \
                "$here/runtime_reads.c" "$lib/sail.c" "$lib/sail_failure.c" "$lib/sail_config.c" \
                "$lib/cJSON.c" "$lib/rts.c" "$lib/elf.c" -L "$gmp/lib" -lgmp -lz -o test
            ./test >"$level"
        done
    )
    "$SAIL_GENERATION" tools "$dir/manifest" >"$dir/recheck"
    cmp "$dir/tools.json" "$dir/recheck"
    "$RUNTIME_READS" trial "$mode" "$dir" >"$dir/details.json"
    cp "$dir/output.c" "$out/$mode.c"
done
"$RUNTIME_READS" report "$work" "$out" >"$work/report.json"
cp "$work/report.json" "$out/report.json"
"$RUNTIME_READS" summary "$out/report.json"
