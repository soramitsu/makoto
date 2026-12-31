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
sh "$root/toolchain/input.sh" "$tmp" sample > "$tmp/source"
"$layout" sample::read sample::last sample::second < "$tmp/source" > "$tmp/good"
grep -Fq 'sample::read(&' "$tmp/good"
grep -Fq 'x[255] as u8' "$tmp/good"
grep -Fq 'sample::second(&x)' "$tmp/good"

# The record belongs to its declaring module. Byte slices match
# across modules.
cp "$here/sample.mkt" "$tmp/mirror.mkt"
cp "$here/sample.spec.mkt" "$tmp/mirror.spec.mkt"
printf 'mod sample;\nmod mirror;\nfn main() {}\n' > "$tmp/main.mkt"
sh "$root/toolchain/input.sh" "$tmp" sample mirror > "$tmp/pair"
"$layout" sample::read sample::second sample::last --guides mirror::outline mirror::length mirror::last \
    sample::outline sample::owned sample::direct sample::hidden < "$tmp/pair" > "$tmp/guided"
sed -n '/^pub fn attach(/,/^}/p' "$tmp/guided" > "$tmp/pairs"
grep -Fq 'b"mirror::length"' "$tmp/pairs"
grep -Fq 'b"mirror::last"' "$tmp/pairs"
grep -Fq 'b"sample::outline"' "$tmp/pairs"
if grep -Eq 'mirror::outline|sample::(owned|direct|hidden|second|read)' "$tmp/pairs"; then
    echo 'Accepted incompatible guide' >&2
    exit 1
fi

# A fixed array must also agree on its extent.
for ext in mkt spec.mkt; do
    sed 's/\[u8; 256\]/[u8; 255]/g;s/data\[255\]/data[254]/g' "$here/sample.$ext" > "$tmp/mirror.$ext"
done
sh "$root/toolchain/input.sh" "$tmp" sample mirror > "$tmp/narrow"
"$layout" sample::last --guides mirror::last < "$tmp/narrow" > "$tmp/guided"
sed -n '/^pub fn attach(/,/^}/p' "$tmp/guided" > "$tmp/pairs"
if grep -Fq 'b"mirror::last"' "$tmp/pairs"; then
    echo 'Accepted a guide with a different array extent' >&2
    exit 1
fi

# Before the separator a function may serve as both guide and objective.
"$layout" sample::second sample::length < "$tmp/source" > "$tmp/both"
sed -n '/^pub fn attach(/,/^}/p' "$tmp/both" > "$tmp/pairs"
grep -Fq 'b"sample::length"' "$tmp/pairs"
grep -Fq 'b"sample::second"' "$tmp/pairs"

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
refuse --guides sample::read
refuse sample::second --guides
refuse sample::second --guides sample::length --guides sample::last
refuse sample::second --guides sample::second
refuse sample::second --guides sample::missing

# Check even an unpaired guide's callees before emitting any adapter.
sed 's/fn byte(x: u8) -> u8 {/fn byte(x: u8) -> u8 uses io {/' "$tmp/source" > "$tmp/input"
refuse sample::second --guides sample::last

# Graph signatures bind slices by position and type. A second module
# keeps those types with different names. The local preview reaches
# the objective and cannot guide it.
for ext in mkt spec.mkt; do
    cp "$root/examples/learn-shapes/src/network.$ext" "$tmp/network.$ext"
    sed 's/nodes/weights/g;s/src/starts/g;s/dst/ends/g;s/root/focus/g' \
        "$tmp/network.$ext" > "$tmp/alternate.$ext"
done
printf 'mod network;\nmod alternate;\nmod sample;\nfn main() {}\n' > "$tmp/main.mkt"
sh "$root/toolchain/input.sh" "$tmp" network alternate sample > "$tmp/graph"
"$layout" network::influence --guides network::preview alternate::influence sample::length \
    < "$tmp/graph" > "$tmp/calls"
grep -Fq 'exact::graph(b"u32",&mut axes)' "$tmp/calls"
grep -Fq 'encoding: GRAPH' "$tmp/calls"
sed -n '/^fn evaluate_graph(/,/^}/p' "$tmp/calls" | grep -Fq 'network::influence(&nodes,&src,&dst,root)'
sed -n '/^pub fn attach(/,/^}/p' "$tmp/calls" > "$tmp/pairs"
grep -Fq 'b"alternate::influence"' "$tmp/pairs"
if grep -Eq 'network::|sample::' "$tmp/pairs"; then
    echo 'Accepted incompatible graph guide' >&2
    exit 1
fi
while IFS= read -r edit; do
    sed "$edit" "$tmp/graph" > "$tmp/input"
    if cmp -s "$tmp/input" "$tmp/graph"; then echo "Missed mutation $edit" >&2; exit 1; fi
    refuse network::influence
done <<'GRAPHS'
s/nodes: &\[u8\]/nodes: \&[u16]/
s/nodes: &\[u8\]/nodes: \&mut [u8]/
s/src: &\[u32\]/src: \&[u64]/
s/src: &\[u32\]/src: \&mut [u32]/
s/dst: &\[u32\]/dst: \&[u8]/
s/dst: &\[u32\]/dst: \&[u32; 2]/
s/root: u32/root: u64/
s/root: u32/root: \&u32/
s/, root: u32) /) /
s/root: u32)/root: u32, extra: u32)/
s/src\.len()/src.len(1)/
s/dst\.len()/dst.width()/
s/nodes\.len()/root.len()/
s/src\.len()/other.src.len()/
s/if nodes\.len()/let nodes = [0u8; 1]; if nodes.len()/
GRAPHS

# Preserve the signed element and whole-vector loan through layout. A
# byte slice and a preview that calls drift are both ineligible guides.
cp "$root/examples/learn-recursive/src/window.mkt" "$root/examples/learn-recursive/src/window.spec.mkt" "$tmp/"
printf 'mod window;\nmod sample;\nfn main() {}\n' > "$tmp/main.mkt"
sh "$root/toolchain/input.sh" "$tmp" window sample > "$tmp/window"
"$layout" window::drift --guides window::preview sample::length < "$tmp/window" > "$tmp/calls"
grep -Fq 'exact::signed_sequence(b"i16",&mut axes)' "$tmp/calls"
grep -Fq 'encoding: SIGNED' "$tmp/calls"
grep -Fq 'fn evaluate_signed(s: &Source, x: &Vec<i8>)' "$tmp/calls"
grep -Fq 'window::drift(&x)' "$tmp/calls"
sed -n '/^pub fn attach(/,/^}/p' "$tmp/calls" > "$tmp/pairs"
if grep -Eq 'window::|sample::' "$tmp/pairs"; then
    echo 'Accepted incompatible window guide' >&2
    exit 1
fi
for ty in 'Vec<i8>' '\&mut Vec<i8>' '\&Vec<u8>' '\&[i8]' '\&Vec<i8>, extra: i8'; do
    sed "s/readings: &Vec<i8>/readings: $ty/g" "$tmp/window" > "$tmp/input"
    refuse window::drift
done

# Change only the temporary frame. Exercise the actual 256-axis and
# recursive expansion limits before the final program is compiled.
while IFS= read -r edit; do
    sed "$edit" "$tmp/source" > "$tmp/input"
    if cmp -s "$tmp/input" "$tmp/source"; then echo "Missed mutation $edit" >&2; exit 1; fi
    refuse sample::read sample::last sample::second
done <<'CHANGES'
s/\[u8; 256\]/[u8; 257]/g
s/\[u8; 256\]/[u8; 0]/g
s/(data: \[u8; 256\])/(data: [u8; 256], extra: u8)/
s/(data: \[u8; 256\])/()/
s/(data: \[u8; 256\])/(ghost data: [u8; 256])/
s/(data: \[u8; 256\])/(data: \&mut [u8; 256])/
/last(data: .* {$/s/(data: \[u8; 256\])/(data: \&[u8])/
s/(data: &\[u8\])/(data: \&[u64])/
s/(data: &\[u8\])/(data: \&[u8], extra: u8)/
s/(data: &\[u8\])/(data: \&mut [u8])/
s/data\.len()/data.len(1)/
s/data\.len()/other.len()/
s/data\.len()/data.other()/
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
