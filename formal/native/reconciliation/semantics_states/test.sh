#!/bin/sh
# Generate both sets of states and replay recorded calls. The retired
# semantics_bodies.py and semantics_flags.py gave the digests, the refusals
# and both C programs.
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
finished=
trap 'status=$?; rm -rf "$tmp"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    reader=$tmp/target/debug/semantics_states
else
    reader=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
digest() { shasum -a 256 | cut -c1-64; }
cd "$tmp"
refuse() {
    reason=$1
    shift
    code=0
    "$reader" "$@" >partial 2>log || code=$?
    test "$code" = 1 && test ! -s partial && printf '%s\n' "$reason" | cmp - log
}
states() {
    "$reader" inputs "$1" >inputs
    test "$(wc -l <inputs)" -eq "$2"
    test "$(digest <inputs)" = "$3"
}
states bodies 2344 02b0a827dfd6f44bec8d8292fcf5cc2ae7acb4a7e0f0889e9c31d305d8a7471f
states flags 668 3510526a62461c2b1870d505124cdfa760bb7281b73769052317c1be57662fe1
sh "$here/../semantics_cases.sh" "$reader" "$here/cases.json" "$here/../semantics_controls/plan.json" \
    "$here/bodies.c.in" "$here/flags.c.in"

# Only the generated model of the qualified build passes with a pin.
jq -j '[.[] | select(.args[0] == "fields" and .output)][0].files["model.c"]' "$here/cases.json" >model.c
"$reader" fields extracted model.c >fields
test "$(jq length fields)" = 32
refuse 'generated C digest' fields pinned model.c

# A recorded report has to name the states of this reader.
printf '{"bytes":%s,"cases":668,"exceptions":347,"inputs":"%s"}\n' 38 \
    fc688c8026195e6e67a83ce86f71561ae6fa7bc7fe9e343726f7cc7fecb15f15 >report
test "$("$reader" recorded flags report)" = ok
sed 's/"cases":668/"cases":667/' report >changed
refuse 'changed test states' recorded flags changed
echo 'Matched 3,012 states.'
finished=yes
