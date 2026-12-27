#!/bin/bash
# Keep Git path spellings byte-for-byte, including newlines. Makoto sorts the
# combined path list, hashes its files and checks the recorded identities.
set -euo pipefail
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
usage() {
    echo "usage: $0 [--checker EXECUTABLE] sources CHECKOUT"
    echo "       $0 [--checker EXECUTABLE] check LOG CHECKOUT RLIB"
    exit "$1"
}
checker=''
if [ "${1-}" = --checker ]; then checker=${2:?}; shift 2; fi
case ${1-} in
    -h|--help) usage 0 ;;
    sources) [ "$#" -eq 2 ] || usage 2 >&2; checkout=$2 ;;
    check) [ "$#" -eq 4 ] || usage 2 >&2; checkout=$3 ;;
    *) usage 2 >&2 ;;
esac
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
if [ -z "$checker" ]; then
    cp -R "$here/reference/Kamotsu.toml" "$here/reference/src" "$tmp/"
    if ! "${KAMOTSU:-kamotsu}" --package "$tmp" build > "$tmp/build" 2>&1; then
        cat "$tmp/build" >&2
        exit 1
    fi
    checker=$tmp/target/debug/rust_identity
fi
git -C "$checkout" ls-files --cached --others --exclude-standard -z -- crates/norito > "$tmp/git"
while IFS= read -r -d '' name; do
    if [ -f "$checkout/$name" ]; then printf '%s\0' "$name"; fi
done < "$tmp/git" > "$tmp/paths"
if [ "$1" = sources ]; then
    "$checker" "$checkout" "$tmp/paths"
else
    revision=$(git -C "$checkout" rev-parse HEAD)
    "$checker" "$checkout" "$tmp/paths" "$2" "$revision" "$4"
fi
