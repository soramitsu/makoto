#!/usr/bin/env bash
# Shared build adapter for the concrete and portable proof readers.
: "${here:?}"
# Use the image and archive readers built from this checkout. The proof
# supplier controls neither the manifest nor the executables on this path.
build_reader() {
    # The Core observer is linked with two libraries of this checkout.
    if [ "$1" = core_observer ]; then
        for library in word_terms core_model; do
            mkdir "$work/$library"
            cp -R "$here/../$library/Kamotsu.toml" "$here/../$library/src" "$work/$library/"
        done
    fi
    src=$here/../$1 name=${1##*/}
    mkdir "$work/$name"
    cp -R "$src/Kamotsu.toml" "$src/src" "$work/$name/"
    "${KAMOTSU:-kamotsu}" --package "$work/$name" build >&2
    printf '%s\n' "$work/$name/target/debug/$name"
}
