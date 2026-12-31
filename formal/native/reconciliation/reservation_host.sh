#!/usr/bin/env bash
# All input images are data. The image reader and the binders inspect
# exactly the same private bytes. Neither retained binary is executed.
set -euo pipefail

reservation_init() {
    here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd -P)
    work=$(mktemp -d "${TMPDIR:-/tmp}/reservation.XXXXXXXX")
    work=$(cd "$work" && pwd -P)
    trap 'rm -rf "$work"' EXIT
    # A host that is stopped has not refused anything. Status 1 would say so.
    trap 'echo "stopped by a signal" >&2; exit 143' HUP INT TERM
    : >"$work/empty"
}

receipt_reader() {
    sh "$here/receipt_build.sh" "$1" "$work/$1" || return 1
    echo "$work/$1"
}
# A program that ends with status 0 but prints nothing has not answered.
# This is the rule of run_checker in core_binding.py, with its text.
answered() {
    [[ ! -s $1 ]] || return 0
    echo 'invalid Core inputs' >&2
    return 1
}
# Pass on the answer of one program, never of a function with more steps:
# errexit is off inside. The status of a failed program is kept.
reply() {
    local held
    held=$(mktemp "$work/reply.XXXXXXXX") || return 1
    "$@" >"$held" || return
    answered "$held" && cat "$held" && rm -f "$held"
}
# The same for a decimal number.
number() {
    local digits
    digits=$(reply "$@") || return
    [[ $digits =~ ^[0-9]+$ ]] || { echo 'invalid Core inputs' >&2; return 1; }
    echo "$digits"
}

build_reader() {
    local package=$1 src=$here/$1
    case $package in
        capture_rows|measured_code|seed_words|refill_words) receipt_reader "$package"; return ;;
        image|s1_package|batch_controls) src=$here/../$package ;;
        archive_replay|path_formulas|adaptive_rows|baseline_checks|adaptive_release|payment_links|batch_release|column_controls|replay|projection_inputs|boundary_words|bridge_calls|lifetime_events) ;;
        lean_schedule|goal_transitions|count_projection|closure_checks|archive_mutations|caller_consistency|stack_checks|deferred_checks|caller_checks|delta_rows|batch_adapter|batch_walk|llvm_batch) ;;
        boundary_bindings|acquire_words|reservation_words|proof_series|lifetime_words|bounded_words|timed_closure) ;;
        *) return 2 ;;
    esac
    mkdir "$work/$package"
    cp -R "$src/src" "$src/Kamotsu.toml" "$work/$package/"
    "${KAMOTSU:-kamotsu}" --package "$work/$package" build >&2
    local executable=$package
    if [[ $package == replay ]]; then executable=timing_replay; fi
    echo "$work/$package/target/debug/$executable"
}

load_reservation() {
    local directory=$1 out=$2
    MAKOTO_IMAGE_READER=${MAKOTO_IMAGE_READER:-$(build_reader image)}
    BOUNDARY_BINDINGS=${BOUNDARY_BINDINGS:-$(build_reader boundary_bindings)}
    RESERVATION_WORDS=${RESERVATION_WORDS:-$(build_reader reservation_words)}
    mkdir "$out"
    cp "$directory/project" "$out/project"
    reply "$MAKOTO_IMAGE_READER" index "$out/project" >"$out/index"
    reply "$MAKOTO_IMAGE_READER" code "$out/project" "$here/boundary_bindings/reservation.json" >"$out/code"
    reply "$BOUNDARY_BINDINGS" reservation "$out/index" "$out/code" "$out/project" >"$out/layout"
    reply "$RESERVATION_WORDS" bind "$out/layout" >"$out/image"
}
