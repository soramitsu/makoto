#!/bin/sh
# Run a compiler on many inputs and print for each its name, the status and
# the digests of the output and of the messages. Two builds of a compiler
# are the same as far as these inputs show if the lists are.
#   sh replay.sh COMPILER FILE...
compiler=$1
shift
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-replay.XXXXXXXX") || exit 2
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
digest() { if command -v sha256sum > /dev/null 2>&1; then sha256sum; else shasum -a 256; fi | sed 's/ .*//'; }
for file do
    status=0
    "$compiler" < "$file" > "$work/out" 2> "$work/error" || status=$?
    echo "$(basename "$(dirname "$file")")/$(basename "$file") $status $(digest < "$work/out") $(digest < "$work/error")"
done
