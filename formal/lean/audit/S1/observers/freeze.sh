#!/bin/sh
# Keep the production modules that an observer is built from.
#   freeze.sh copy ROOT NEW DIR...   copy the standard library, the build
#                                    scripts, these observers and each DIR
#   freeze.sh check ROOT COPY        compare every file of the copy with ROOT
# The build script in the copy then builds from the copy.
set -eu
usage() { echo "usage: freeze.sh copy ROOT NEW DIR... | check ROOT COPY" >&2; exit 2; }
[ "$#" -ge 3 ] || usage
mode=$1 root=$2 copy=$3
shift 3
case $mode in
    copy)
        [ "$#" -gt 0 ] || usage
        mkdir "$copy"
        printf '%s\n' std toolchain/build-tool.sh toolchain/input.sh toolchain/host \
            formal/lean/audit/S1/observers "$@" > "$copy/frozen"
        while IFS= read -r path; do
            [ -e "$root/$path" ] || { echo "freeze.sh: no $path in $root" >&2; exit 1; }
            case $path in */*) mkdir -p "$copy/${path%/*}" ;; esac
            cp -R "$root/$path" "$copy/$path"
        done < "$copy/frozen"
        ;;
    check)
        [ "$#" = 0 ] || usage
        while IFS= read -r path; do
            diff -r "$root/$path" "$copy/$path" || { echo "freeze.sh: $path has changed" >&2; exit 1; }
        done < "$copy/frozen"
        ;;
    *) usage ;;
esac
