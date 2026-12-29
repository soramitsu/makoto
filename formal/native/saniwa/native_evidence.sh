#!/bin/sh
# Caller must first replay the matching source certificate. Saniwa
# regenerates the goals and checks every object in both modes.
set -eu
umask 077
usage() {
    echo 'usage: sh native_evidence.sh FAMILY IMAGE CORE OFUDA NEW_WORK [PREVIOUS]' >&2
    exit 2
}
[ "$#" -eq 5 ] || [ "$#" -eq 6 ] || usage
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
root=$(CDPATH='' cd "$here/../../.." && pwd -P)
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
trap 'exit 1' HUP INT TERM
reader=${MAKOTO_EVIDENCE_BUNDLE:-}
if [ -z "$reader" ]; then
    cp -R "$here/evidence_bundle/Kamotsu.toml" "$here/evidence_bundle/src" "$scratch/"
    "${KAMOTSU:-kamotsu}" --package "$scratch" build >&2
    reader=$scratch/target/debug/evidence_bundle
fi
operation=produce
if [ "$#" = 6 ]; then operation=replay; fi
mode=$("$reader" mode "$operation" "$1")
absolute() {
    case "$1" in
        /*) printf '%s\n' "$1" ;;
        *) printf '%s/%s\n' "$PWD" "$1" ;;
    esac
}
image=$(absolute "$2")
core=$(absolute "$3")
ofuda=$(absolute "$4")
work=$(absolute "$5")
mkdir "$work"
bundle=$work/native.a2.json
if [ "$#" = 6 ]; then cp "$(absolute "$6")" "$bundle"; fi
mkdir "$scratch/base"
base=$(CDPATH='' cd "$scratch/base" && pwd -P)
if ! (cd "$root" && cargo run --release --locked -q -p saniwa --example norito_native -- \
        "$mode" "$image" "$core" "$ofuda" "$base" "$bundle") >"$work/saniwa.log" 2>&1; then
    tail -c 4000 "$work/saniwa.log" >&2
    exit 1
fi
"$reader" summary "$bundle" "$image" "$core" "$ofuda"
