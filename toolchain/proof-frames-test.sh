#!/bin/sh
# Check the issuer's real frame reader against the S0 identity export.
# This exercises signed descriptors and the last byte of a mutated Vec.
set -eu
derive=${1:?expected makoto-derive}
driver=${2:?expected makoto-package}
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-proof-frames.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
pkg=$work/frames
mkdir -p "$pkg/src"
cat > "$pkg/Kamotsu.toml" <<'MANIFEST'
[package]
name = "seed_reissue"
version = "0.1.0"
edition = "2027"
[toolchain]
makoto = "0.2.0"
[capabilities]
io = true
alloc = true
env = true
fs = true
MANIFEST
printf 'mod proof_frames;\nmod files;\nfn main() {}\n' > "$pkg/src/main.mkt"
for name in files proof_frames; do
    cp "$here/tools/$name.mkt" "$here/tools/$name.spec.mkt" "$pkg/src/"
done
"$driver" source "$pkg" > "$work/input"
"$derive" inventory-full "$work/input" > "$work/archive"
if command -v sha256sum >/dev/null 2>&1; then
    hash=$(sha256sum < "$work/archive")
else
    hash=$(shasum -a 256 < "$work/archive")
fi
[ "${hash%% *}" = f8cee1a245cf73a5beeec4cac2eb57aca65b6a2a46c045af0d03041f1020a219 ]
"$derive" replay-stream "$work/input" > "$work/stream"
grep -Fxq 'makoto-stream-replay/1 156 sha256:0b3f3450d920f2830d0050f113d1d423239e099f9879d7b6e628d2debf4b0f5d' "$work/stream"

refuse() {
    sed "$1" "$here/tools/proof_frames.spec.mkt" > "$pkg/src/proof_frames.spec.mkt"
    "$driver" source "$pkg" > "$work/input"
    rc=0
    "$derive" inventory-full "$work/input" > "$work/out" 2> "$work/error" || rc=$?
    [ "$rc" = 1 ] && [ ! -s "$work/out" ] || exit 1
    grep -Fq "Cannot establish proof_frames::$2" "$work/error"
}
refuse 's/read_size(0) admits 67108866/read_size(0) admits 67108865/' '@example1#'
refuse 's/73\]) forbids true/73]) admits true/' '@example7#'
refuse 's/72, 10\]) admits true/72, 11]) admits true/' '@example6#'
echo 'Matched all 156 frame reader statements and rejected three false examples.'
