#!/bin/sh
# Run both authenticated archive checks and compare the pinned Arm revisions.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
usage() {
    echo 'usage: sail_preflight.sh --old DIR --new DIR --sail-0171 FILE --sail-019 FILE --bundle DIR [--out FILE]'
}
old= new= early= later= bundle= out=
while [ "$#" -gt 0 ]; do
    case $1 in
        --help|-h) usage; exit 0 ;;
    esac
    if [ "$#" -lt 2 ] || [ -z "$2" ]; then usage >&2; exit 2; fi
    case $1 in
        --old) old=$2 ;;
        --new) new=$2 ;;
        --sail-0171) early=$2 ;;
        --sail-019) later=$2 ;;
        --bundle) bundle=$2 ;;
        --out) out=$2 ;;
        *) usage >&2; exit 2 ;;
    esac
    shift 2
done
if [ -z "$old" ] || [ -z "$new" ] || [ -z "$early" ] || [ -z "$later" ] || [ -z "$bundle" ]; then
    usage >&2
    exit 2
fi
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
build() {
    mkdir "$work/$1"
    cp -R "$here/$1/src" "$here/$1/Kamotsu.toml" "$work/$1/"
    "${KAMOTSU:-kamotsu}" --package "$work/$1" build >&2
}
if [ -z "${SAIL_PREFLIGHT:-}" ]; then
    build sail_preflight
    SAIL_PREFLIGHT=$work/sail_preflight/target/debug/sail_preflight
fi
if [ -z "${ARM_SOURCES:-}" ]; then
    build arm_sources
    ARM_SOURCES=$work/arm_sources/target/debug/arm_sources
fi
root() {
    if [ "$(basename "$1")" = src ]; then dirname "$1"; else printf '%s\n' "$1"; fi
}
old=$(root "$old")
new=$(root "$new")
"$ARM_SOURCES" inspect old "$old" >"$work/old.json"
"$ARM_SOURCES" inspect new "$new" >"$work/new.json"
# Decompress only the private copies authenticated by Makoto. The reader
# verifies the expanded tar digests too. Nothing in either archive runs.
unset BZIP BZIP2
archive() {
    "$SAIL_PREFLIGHT" authenticate "$1" "$2" "$work/$1.tbz"
    bzip2 -dc <"$work/$1.tbz" >"$work/$1.tar"
}
archive 0.17.1 "$early"
archive 0.19 "$later"
set -- "$bundle/arm64/observations.json" "$work/old.json" "$work/new.json" \
    "$old" "$new" "$work/0.17.1.tar" "$work/0.19.tar"
if [ -n "$out" ]; then
    "$SAIL_PREFLIGHT" save "$@" "$out"
else
    "$SAIL_PREFLIGHT" compare "$@"
fi
