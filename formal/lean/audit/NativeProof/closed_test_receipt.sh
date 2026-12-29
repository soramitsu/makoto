#!/usr/bin/env bash
# Check wire shape, evidence routing and release identity for /5.
set -euo pipefail
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
data=$here/receipt_identity
usage() { echo 'usage: closed_test_receipt.sh [--controls] [--ofuda FILE ...]'; }
invalid() { usage >&2; exit 2; }
controls=false
archives=()
while (( $# )); do
    case $1 in
        -h|--help) usage; exit 0 ;;
        --controls) controls=true ;;
        --ofuda) (( $# >= 2 )) || invalid; shift; [[ -n $1 && $1 != --* ]] || invalid; archives+=("$1") ;;
        --ofuda=?*) archives+=("${1#*=}") ;;
        *) invalid ;;
    esac
    shift
done
if ! "$controls" && (( ${#archives[@]} == 0 )); then invalid; fi
if [[ -z ${RECEIPT_IDENTITY:-} ]]; then
    work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-closed.XXXXXXXX")
    work=$(CDPATH='' cd "$work" && pwd -P)
    trap 'rm -r "$work"' EXIT
    trap 'exit 1' HUP INT TERM
    cp -R "$data"/{Kamotsu.toml,src} "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    RECEIPT_IDENTITY=$work/target/debug/receipt_identity
fi
if "$controls"; then "$RECEIPT_IDENTITY" closed-controls "$data/closed.json"; fi
if (( ${#archives[@]} )); then
    for archive in "${archives[@]}"; do
        path=$archive
        case $path in /*) ;; *) path=$PWD/$path ;; esac
        stem=$path
        case ${path##*/} in *.*) stem=${path%.*} ;; esac
        "$RECEIPT_IDENTITY" closed "$path" "$here/../../Makoto/Prelude.lean" "$stem.evidence" "$archive"
    done
fi
echo 'Encoding and identity checks only. Source goals, eligibility and execution claims require proof replay.'
