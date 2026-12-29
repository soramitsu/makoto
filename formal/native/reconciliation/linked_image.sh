#!/usr/bin/env bash
# Each public reader selects its own unique text symbols. Neither the
# untrusted image nor a file from its directory is ever executed.
set -euo pipefail
source "$(dirname "${BASH_SOURCE[0]}")/reservation_host.sh"

linked_snapshot() {
    [[ -f $1 && ! -L $1 ]] || { echo 'missing or indirect image' >&2; return 1; }
    MAKOTO_IMAGE_READER=${MAKOTO_IMAGE_READER:-$(build_reader image)}
    BOUNDARY_BINDINGS=${BOUNDARY_BINDINGS:-$(build_reader boundary_bindings)}
    cp "$1" "$work/program"
    "$MAKOTO_IMAGE_READER" index "$work/program" >"$work/index"
}

linked_read() {
    "$MAKOTO_IMAGE_READER" code "$work/program" "$here/boundary_bindings/$1.json" >"$work/code"
    "$BOUNDARY_BINDINGS" "$1-$2" "$work/code" "$work/index" "$work/program"
}

linked_image() {
    local name=$1 image='' mode=report
    shift
    while (( $# )); do
        case $1 in
            -h|--help) echo "usage: bash ${name}_image.sh --image FILE [--controls]"; return ;;
            --controls) mode=controls ;;
            --image=*) image=${1#*=} ;;
            --image) [[ $# -ge 2 && $2 != --* ]] || return 2; image=$2; shift ;;
            *) return 2 ;;
        esac
        shift
    done
    [[ $image ]] || return 2
    reservation_init
    linked_snapshot "$image"
    if [[ $name == lifetime ]]; then
        linked_read "$name" "$mode" >"$work/record"
        release_checks "$mode"
    else
        linked_read "$name" "$mode"
    fi
}
