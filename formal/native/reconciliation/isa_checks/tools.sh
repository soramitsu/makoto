#!/bin/sh
# usage: tools.sh TOOLS [PACKAGE...]
# Build the programs of controls.sh, access.sh, handler.sh and regions.sh
# into the directory TOOLS. MAKOTO_DRIVER is the self-hosted driver. It
# does not accept relocation yet, which KAMOTSU builds.
set -eu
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
        access_observer pcode_checks runtime_observer
fi
for name in "$@"; do
    if [ "$name" = relocation ]; then
        mkdir "$tools/$name.build"
        cp -R "$here/$name/src" "$here/$name/Kamotsu.toml" "$tools/$name.build/"
        "${KAMOTSU:-kamotsu}" --package "$tools/$name.build" build >&2
        mv "$tools/$name.build/target/debug/$name" "$tools/$name"
        rm -rf "$tools/$name.build"
    else
        sh "$here/../selfhost.sh" --ordinary "${MAKOTO_DRIVER:?set MAKOTO_DRIVER to the self-hosted package driver}" \
            "$here/$name" "$tools/$name" >&2
    fi
done
