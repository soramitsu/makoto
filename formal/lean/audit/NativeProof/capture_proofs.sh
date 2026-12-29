#!/usr/bin/env bash
# Consume observer projections only in the disposable proof directory.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
if [[ $# != 1 || ( $1 != --sources && $1 != --arena && $1 != --plain && $1 != --transfer ) ]]; then
    echo "Usage: $0 --sources | --arena | --plain | --transfer" >&2
    exit 2
fi
tmp=$(mktemp -d "${TMPDIR:-/tmp}/capture-proof.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
build_capture() {
    local name=$1
    mkdir "$tmp/$name"
    cp -R "$here/$name/"{Kamotsu.toml,src} "$tmp/$name/"
    "${KAMOTSU:-kamotsu}" --package "$tmp/$name" build >&2
    printf '%s\n' "$tmp/$name/target/debug/$name"
}
if [[ -z ${CAPTURE_PROOFS:-} ]]; then CAPTURE_PROOFS=$(build_capture capture_proofs); fi
if [[ $1 == --sources ]]; then
    ln -s "$here" proof_templates
else
    ln -s "$here/capture_proofs/templates" proof_templates
fi
if [[ $1 == --transfer ]]; then
    if [[ -z ${TRANSFER_PROOFS:-} ]]; then TRANSFER_PROOFS=$(build_capture transfer_proofs); fi
    set -C
    "$TRANSFER_PROOFS" cases cases.json "$here/transfer_proofs/Rejections.lean.in" > Rejections.evidence
    "$TRANSFER_PROOFS" capture transfer.json "$here/transfer_proofs/Observation.lean.in" > TransferCapture.evidence
    bash "$here/transport.sh" > stream-modules
fi
"$CAPTURE_PROOFS" "$1"
