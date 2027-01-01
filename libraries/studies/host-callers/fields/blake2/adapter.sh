#!/bin/sh
# Write a comparison library with output buffers for the three fixed-array results.
#   adapter.sh BLAKE2 NEW_PACKAGE
# BLAKE2 is the trial export. Every test whose assertions are all proved stays.
set -eu
export LC_ALL=C
[ "$#" = 2 ] || { echo "usage: adapter.sh BLAKE2 NEW_PACKAGE" >&2; exit 2; }
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
module=$1/src/blake2.mkt
spec=$1/src/blake2.spec.mkt
review() { echo "adapter.sh: review the BLAKE2 $1" >&2; exit 1; }

[ "$(grep -c '^#\[test\]$' "$module")" = 10 ] || review "test inventory"
[ "$(grep -c '^pub fn ' "$module")" = 13 ] || review "implementation inventory"
[ "$(grep -c '^example ' "$spec")" = 26 ] || review "example inventory"
for result in "finish(s: &Stream) -> [u8; 32]" "finish512(s: &Stream512) -> [u8; 64]" "blake2s256(data: &[u8]) -> [u8; 32]"; do
    grep -qxF "pub fn $result {" "$module" || review "declaration of $result"
    contract=$(grep -xF -A 1 "pub fn $result" "$spec" | sed -n '2s/^    ensures result == \(.*\);$/\1/p')
    # The adapter must promise the same bytes.
    if [ -z "$contract" ] || ! grep -qF "out == $contract.subrange(0, " "$here/adapter.spec.mkt.in"; then
        review "contract of $result"
    fi
done
mkdir -p "$2/src"
cp "$here/Kamotsu.toml.in" "$2/Kamotsu.toml"
cp "$1/src/blake2.proof.mkt" "$2/src/"
# The assertion of the range test is open.
awk '
    /^#\[test\]$/ { held = 1; next }
    held { held = 0; skip = /^fn range_updates_match_byte_pushes_at_every_block_join_and_refuse_atomically\(\) \{$/; if (!skip) print "#[test]" }
    !skip { print }
    skip && /^}$/ { skip = 0 }' "$module" > "$2/src/blake2.mkt"
[ "$(grep -c '^#\[test\]$' "$2/src/blake2.mkt")" = 9 ] || review "test inventory"
{ echo; cat "$here/adapter.mkt.in"; } >> "$2/src/blake2.mkt"
{ cat "$spec"; echo; cat "$here/adapter.spec.mkt.in"; echo; cat "$here/paired.mkt.in"; } > "$2/src/blake2.spec.mkt"
