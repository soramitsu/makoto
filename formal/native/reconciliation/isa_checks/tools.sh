#!/bin/sh
# usage: tools.sh TOOLS [PACKAGE...]
# Build the programs that the other scripts here run into the directory
# TOOLS. MAKOTO_DRIVER is the self-hosted driver. It does not accept four
# of the packages yet, which KAMOTSU builds.
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(CDPATH='' cd -- "$(dirname "$0")/.." && pwd)
if [ "$#" -lt 1 ]; then
    echo 'usage: tools.sh TOOLS [PACKAGE...]' >&2
    exit 2
fi
mkdir -p "$1"
tools=$(CDPATH='' cd -- "$1" && pwd)
shift
if [ "$#" = 0 ]; then
    set -- isa_checks object_layout sail_masks handler_checks symbolic_circuit relocation \
        access_observer pcode_checks runtime_observer step_trials symbolic_batch path_schedule \
        image_fields projection lean_schedule
fi
for name in "$@"; do
    case $name in
        relocation|image_fields|projection|lean_schedule)
            mkdir "$tools/$name.build"
            cp -R "$here/$name/src" "$here/$name/Kamotsu.toml" "$tools/$name.build/"
            "${KAMOTSU:-kamotsu}" --package "$tools/$name.build" build >&2
            built=$tools/$name.build/target/debug/$name
            if [ ! -x "$built" ]; then echo "no program $name" >&2; exit 1; fi
            mv "$built" "$tools/$name"
            rm -rf "$tools/$name.build" ;;
        *)
            sh "$here/../toolchain.sh" --ordinary "${MAKOTO_DRIVER:?set MAKOTO_DRIVER to the self-hosted package driver}" \
                "$here/$name" "$tools/$name" >&2 ;;
    esac
    # A compiler that ends with 0 and writes nothing did not build it.
    if [ ! -x "$tools/$name" ]; then echo "no program $name" >&2; exit 1; fi
done
