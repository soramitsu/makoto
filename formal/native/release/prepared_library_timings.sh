#!/bin/sh
# Resolve the two archive locations and copy their data into a fresh
# directory. Never execute the archived benchmark or load either dylib.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
proof='' timing='' out='' mode='' compiler=''
usage() {
    echo "usage: $0 --proof FILE --timings FILE --out FILE [--seed PATH | --kamotsu PATH]"
    exit "$1"
}
while [ "$#" -gt 0 ]; do
    case $1 in -h|--help) usage 0 ;; esac
    [ -n "${2:-}" ] || usage 2 >&2
    case $1 in
        --proof) proof=$2 ;;
        --timings) timing=$2 ;;
        --out) out=$2 ;;
        --seed|--kamotsu)
            [ -z "$mode" ] || usage 2 >&2
            mode=$1
            compiler=$2 ;;
        *) usage 2 >&2 ;;
    esac
    shift 2
done
[ -n "$proof" ] && [ -n "$timing" ] && [ -n "$out" ] || usage 2 >&2
tmp=$(mktemp -d "${TMPDIR:-/tmp}/library-timings.XXXXXXXX")
tmp=$(CDPATH='' cd "$tmp" && pwd -P)
pending=
trap 'rm -rf "$tmp"; if [ -n "$pending" ]; then rm -f "$pending"; fi' EXIT
trap 'exit 1' HUP INT TERM
cp "$proof" "$tmp/proof"
cp "$timing" "$tmp/timing"
archive=$(jq -er '(if has("proof_directory") then .proof_directory else "." end) | select(. == "." or
    (startswith("proofs-") and (test("[/[:cntrl:]]") | not)))' "$tmp/proof")
generation=$(jq -er '.directory | select(startswith("run-") and (test("[/[:cntrl:]]") | not))' "$tmp/timing")
native=$(dirname "$(realpath "$proof")")/$archive
run=$(dirname "$timing")/$generation
jq -e --slurpfile archived "$native/$(basename "$proof")" \
    '($archived | length) == 1 and $archived[0] == .' "$tmp/proof" >/dev/null
cmp "$tmp/timing" "$run/$(basename "$timing")"
cp "$native/libnorito_onecall.dylib" "$tmp/binary"
cp "$native/consumer/benchmark.core.json" "$tmp/program"
cp "$native/source/norito.core" "$tmp/library"
cp "$run/adapter/libnorito_qualified.dylib" "$tmp/adapter"
cp "$run/adapter/benchmark.core.json" "$tmp/consumer"
cp "$run/three-call.build.json" "$tmp/public"
cp "$run/three-call.dylib" "$tmp/three-call.dylib"
cp "$run/reference.json" "$tmp/reference"
cp "$run/fixed-prevalidated" "$tmp/driver"
inventory() {
    mkdir "$tmp/$1"
    n=0
    for path in "$run/$1"/*.csv "$run/$1"/.*.csv "$run/$1"/.csv; do
        [ -e "$path" ] || [ -L "$path" ] || continue
        [ -f "$path" ] || exit 1
        cp "$path" "$tmp/$1/"
        n=$((n+1))
    done
    printf '%s' "$n"
}
one=$(inventory one-call)
three=$(inventory three-call)
if jq -e 'has("makoto_reference")' "$tmp/timing" >/dev/null; then
    cp "$run/three-call/original-report.json" "$tmp/three-call/"
    cp "$run/driver.input" "$run/crc_reference.mkt" "$tmp/"
fi
if [ -n "$mode" ]; then set -- "$mode" "$compiler"; fi
sh "$here/prepared_timings/build.sh" "$tmp" "$@" >&2
[ ! -d "$out" ] || exit 1
pending=$(mktemp "$out.XXXXXXXX")
(cd "$tmp" && ./check "$one" "$three") > "$pending"
mv -f "$pending" "$out"
pending=
jq -r '.image_sha256' "$out"
