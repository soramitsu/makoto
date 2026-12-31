#!/usr/bin/env bash
# All input images are data. The image reader and the binders inspect
# exactly the same private bytes. Neither retained binary is executed.
set -euo pipefail

reservation_init() {
    here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd -P)
    work=$(mktemp -d "${TMPDIR:-/tmp}/reservation.XXXXXXXX")
    work=$(cd "$work" && pwd -P)
    trap 'rm -rf "$work"' EXIT
    trap 'exit 1' INT TERM HUP
    : >"$work/empty"
}

receipt_reader() {
    sh "$here/receipt_build.sh" "$1" "$work/$1" || return 1
    echo "$work/$1"
}

build_reader() {
    local package=$1 src=$here/$1
    case $package in
        capture_rows|measured_code) receipt_reader "$package"; return ;;
        image|s1_package) src=$here/../$package ;;
        projection_inputs|boundary_words|bridge_calls|lifetime_events) ;;
        boundary_bindings|acquire_words|reservation_words|proof_series|lifetime_words|bounded_words|timed_closure) ;;
        *) return 2 ;;
    esac
    mkdir "$work/$package"
    cp -R "$src/src" "$src/Kamotsu.toml" "$work/$package/"
    "${KAMOTSU:-kamotsu}" --package "$work/$package" build >&2
    echo "$work/$package/target/debug/$package"
}

load_reservation() {
    local directory=$1 out=$2
    MAKOTO_IMAGE_READER=${MAKOTO_IMAGE_READER:-$(build_reader image)}
    BOUNDARY_BINDINGS=${BOUNDARY_BINDINGS:-$(build_reader boundary_bindings)}
    RESERVATION_WORDS=${RESERVATION_WORDS:-$(build_reader reservation_words)}
    mkdir "$out"
    cp "$directory/project" "$out/project"
    "$MAKOTO_IMAGE_READER" index "$out/project" >"$out/index"
    "$MAKOTO_IMAGE_READER" code "$out/project" "$here/boundary_bindings/reservation.json" >"$out/code"
    "$BOUNDARY_BINDINGS" reservation "$out/index" "$out/code" "$out/project" >"$out/layout"
    "$RESERVATION_WORDS" bind "$out/layout" >"$out/image"
}
