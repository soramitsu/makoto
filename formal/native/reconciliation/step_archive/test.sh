#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
tmp=$(mktemp -d)
tmp=$(CDPATH='' cd -- "$tmp" && pwd -P)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    bin=$tmp/target/debug/step_archive
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd -P)/$(basename "$1")
fi
cd "$tmp"
sh "$here/controls.sh" "$bin" "$tmp"
src="$tmp/my archive"
target=$src/instructions.bin
for bytes in 32767 32768 32769 65536 65537; do
    dd if=/dev/zero of="$target" bs="$bytes" count=1 2>/dev/null
    "$bin" freeze "$src" "case$bytes" >record
    cmp "$target" "case$bytes/instructions.bin"
    if command -v sha256sum >/dev/null; then hash=$(sha256sum "$target" | cut -c1-64)
    else hash=$(shasum -a 256 "$target" | cut -c1-64)
    fi
    jq -e --arg hash "$hash" --argjson bytes "$bytes" \
        '.["instructions.bin"] == {bytes:$bytes,sha256:$hash}' record >/dev/null
done
echo 'Checked 105 private files, 10 ordered refusals and five streaming boundaries.'
