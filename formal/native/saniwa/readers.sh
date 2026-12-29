#!/usr/bin/env bash
# Shared build adapter for the concrete and portable proof readers.
declare here work
# Use the image and archive readers built from this checkout. The proof
# supplier controls neither the manifest nor the executables on this path.
build_reader() {
    local src=$here/../$1 name=${1##*/}
    mkdir "$work/$name"
    cp -R "$src/Kamotsu.toml" "$src/src" "$work/$name/"
    "${KAMOTSU:-kamotsu}" --package "$work/$name" build >&2
    printf '%s\n' "$work/$name/target/debug/$name"
}
