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
# The reader knows the families. It names the first one without a suffix.
mode=$("$reader" mode "$operation" "$1")
family=scalar
case $mode in "$operation"-*) family=${mode#"$operation"-} ;; esac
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
program=$(sh "$here/linked_proofs/build.sh")
# The goal programs see only the image and Core, never the bundle.
emit() {
    case $family in
        loops) sh "$here/length_loop.sh" "$image" "$core" ;;
        tails) sh "$here/tail_goals.sh" "$image" "$core" ;;
        spans|span-transfer) bash "$here/span_goals.sh" "$family" "$image" "$core" ;;
        padding) sh "$here/../padding_effects/check.sh" --emit "$image" "$core" ;;
        *) sh "$here/verify.sh" --emit "$family" "$image" "$core" ;;
    esac
}
if ! emit >"$scratch/goals" 2>"$work/saniwa.log"; then
    tail -c 4000 "$work/saniwa.log" >&2
    exit 1
fi
if ! "$program" native "$operation" "$image" "$core" "$ofuda" "$scratch/goals" "$here" "$base" "$bundle" \
        >"$work/saniwa.log" 2>&1; then
    tail -c 4000 "$work/saniwa.log" >&2
    exit 1
fi
"$reader" summary "$bundle" "$image" "$core" "$ofuda"
