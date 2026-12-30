#!/bin/sh
# Keep compiler framing, signature checks and rejection independent of
# the generated search executable. No refusal may leave a partial adapter.
set -eu
[ "$#" -eq 1 ] && [ -x "$1" ] || exit 2
layout=$1
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
root=$(CDPATH='' cd "$here/../../../../.." && pwd -P)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-layout.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cp "$here/sample.mkt" "$here/sample.spec.mkt" "$tmp/"
printf 'mod sample;\nfn main() {}\n' > "$tmp/main.mkt"
sh "$root/selfhost/input.sh" "$tmp" sample > "$tmp/source"
"$layout" sample::read sample::last < "$tmp/source" > "$tmp/good"
grep -Fq 'sample::read(&' "$tmp/good"
grep -Fq 'x[255] as u8' "$tmp/good"

refuse() {
    status=0
    "$layout" "$@" < "$tmp/input" > "$tmp/out" 2> "$tmp/error" || status=$?
    if [ "$status" -ne 1 ] || [ -s "$tmp/out" ] || ! grep -Fq 'Cannot link search objective' "$tmp/error"; then
        echo "Unexpected layout response for $* ($status)" >&2
        exit 1
    fi
}

cp "$tmp/source" "$tmp/input"
refuse
refuse sample::read sample::read
refuse sample::last sample::absent
refuse sample::byte
refuse 'sample::read()'
refuse 'sample::read '
refuse other::last

# Change only the temporary frame. Exercise the actual 256-axis and
# recursive expansion limits before the final program is compiled.
while IFS= read -r edit; do
    sed "$edit" "$tmp/source" > "$tmp/input"
    if cmp -s "$tmp/input" "$tmp/source"; then echo "Missed mutation $edit" >&2; exit 1; fi
    refuse sample::read sample::last
done <<'CHANGES'
s/\[u8; 256\]/[u8; 257]/g
s/\[u8; 256\]/[u8; 0]/g
s/(data: \[u8; 256\])/(data: [u8; 256], extra: u8)/
s/(data: \[u8; 256\])/()/
s/(data: \[u8; 256\])/(ghost data: [u8; 256])/
s/(data: \[u8; 256\])/(data: \&mut [u8; 256])/
s/(data: \[u8; 256\])/(data: \&[u16])/
s/(data: \[u8; 256\])/(data: \&[u8], extra: u8)/
s/(data: \[u8; 256\])/(data: \&mut [u8])/
s/(data: \[u8; 256\])/(data: \&u8)/
s/pub fn last(data: \[u8; 256\]) -> u8/pub fn last(data: [u8; 256]) -> bool/
s/pub fn last/pub partial fn last/
s/    ensures result == data/    requires data[0] > 0 ensures result == data/
s/-> u8 {/-> u8 uses io {/
s/fn byte(x: u8) -> u8 {/fn byte(x: u8) -> u8 uses io {/
s/fn byte(x:/partial fn byte(x:/
s/fn byte(x:/#[test] fn byte(x:/
s/byte(data\[255\])/if false { unknown() } else { byte(data[255]) }/
s/byte(data\[255\])/if false { read_byte() } else { byte(data[255]) }/
s/pub edge:/edge:/
s/pub level: i128/pub level: Edge/
s/pub struct Edge/pub enum Edge/
s/\[u16; 2\]/[u16; 0]/
/derive/d
/last(data: .* {$/s/256/128/
CHANGES
echo 'Search layout, signature and refusal checks passed.'
