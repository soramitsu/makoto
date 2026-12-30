#!/bin/sh
# LP64 layouts, static ranges, linked targets and packed register graphs.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$dir/"
    "${KAMOTSU:-kamotsu}" --package "$dir" build >&2
    bin=$dir/target/debug/model_storage
else
    bin=$(CDPATH="" cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi

cd "$dir"
reject() {
    reason=$1
    shift
    if "$bin" "$@" >out 2>err; then exit 1; fi
    test ! -s out
    test "$(cat err)" = "$reason"
}

# Little-endian words. All fixture addresses fit in the low 32 bits.
word() {
    value=$(($1))
    printf '%b' "$(printf '\\0%03o\\0%03o\\0%03o\\0%03o' \
        "$((value & 255))" "$((value >> 8 & 255))" "$((value >> 16 & 255))" "$((value >> 24 & 255))")"
}
fields() {
    for field do
        word "$field"
        printf '\000\000\000\000'
    done
}
fields 1 1 8 8 4 4 >layout
test "$("$bin" layout layout)" = '[24,8]'
fields 4 4 16 8 >layout
test "$("$bin" layout layout)" = '[24,8]'
i=0
while test "$i" -lt 32; do fields 8 8; i=$((i+1)); done >layout
test "$("$bin" layout layout)" = '[256,8]'
printf x >>layout
reject '' layout layout

ranges() {
    fields 8 24 3 0
    fields "$1" 16 8 1
    printf a
    fields "$2" 4 4 1
    printf b
    fields "$3" 1 1 1
    printf c
}
ranges 8 24 31 >roots
test "$("$bin" ranges roots)" = 3
cp roots changed
fields 7 >>changed
test "$("$bin" ranges changed)" = 3
fields 10 >>changed
reject 'unexpected symbol in model storage' ranges changed
fields 8 24 3 1 >changed
reject 'missing common symbol' ranges changed
ranges 0 24 31 >changed
reject 'overlapping or out-of-range common symbol a' ranges changed
for addr in 8 20; do
    ranges 8 "$addr" 31 >changed
    reject 'overlapping or out-of-range common symbol b' ranges changed
done
ranges 8 26 31 >changed
reject 'misaligned common symbol b' ranges changed
ranges 8 24 32 >changed
reject 'overlapping or out-of-range common symbol c' ranges changed

branch() {
    fields 0 0x2000 "$1" 0
    word "$2"
    word 0
}
pair() {
    fields "$1" 0x27abc "$2"
    word 0x90000008
    word 0xf9400108
    word "$3"
    word "$4"
}
branch 0x2024 0x94000009 >forward
branch 0x1ffc 0x97ffffff >back
pair 1 0x28001 0xb0000008 0x91000508 >direct
pair 2 0x26008 0xf0ffffe8 0xf9400508 >indirect
test "$("$bin" target forward)" = "$((0x2024))"
test "$("$bin" target back)" = "$((0x1ffc))"
test "$("$bin" target direct)" = "$((0x28001))"
test "$("$bin" target indirect)" = "$((0x26008))"
cat forward back direct indirect >linked
test "$("$bin" targets linked)" = 4
branch 0 0x14000009 >changed
reject 'expected BL' target changed
for mask in 1 32 0x400000 0x80000000; do
    pair 1 0 0xb0000008 "$((0x91000508 ^ mask))" >changed
    reject 'wrong page register, opcode or shift' target changed
done
pair 1 0 0xb0000009 0x91000508 >changed
reject 'changed ADRP destination' target changed
pair 1 0 0xb0000008 0xf9400508 >changed
reject 'wrong page register, opcode or shift' target changed
branch 0x2024 0x94000008 >changed
reject 'wrong linked branch target' targets changed
pair 1 0x28001 0xb0000008 0x91000108 >changed
reject 'wrong linked static address' targets changed
pair 2 0x26008 0xf0ffffe8 0xf9400108 >changed
reject 'wrong linked GOT address' targets changed

echo '[["0x7000b000b0007"],["0xa0007"],["0xb0007","0xa"],[0],[0,1]]' >graph
printf '\007\000\000\000\012\000\001\000' >reads
printf '\007\000\013\000\007\000\012\000' >calls
stats='{"register_edges":2,"extra_graph_references":1,"generated_edges":2,"extra_graph_calls":1,"gated_edges":1}'
test "$("$bin" graph graph reads calls)" = "$stats"
cat reads reads >dup
cat calls calls >twice
test "$("$bin" graph graph dup twice)" = "$stats"
printf '\007\000\001\000' >>dup
reject 'compiled register reference absent from C graph' graph graph dup calls
printf '\012\000\007\000' >>twice
reject 'compiled direct call absent from C graph' graph graph reads twice
for list in '0' '0,1'; do
    sed "s/\\[$list\\]/[]/" graph >changed
    reject 'compiled reference outside support' graph changed reads calls
done

test "$("$bin" plan)" = '[248,8,1,[[45,0,1],[93,1,1024]]]'
echo '["wrong input","wrong input","wrong input","wrong input"]' >pins
test "$("$bin" pins pins)" = 4
sed 's/wrong input/accepted/' pins >changed
reject 'accepted changed input' pins changed
echo '["wrong register size or alignment _zPSTATE","overlapping or out-of-range common symbol _zSP_EL0","misaligned common symbol _zR0","wrong linked branch target","wrong linked static address"]' >rejections
test "$("$bin" linked rejections)" = 5
reject 'missing controls' linked pins
for op in 'branch target' 'static address'; do
    sed "s/$op/unknown/" rejections >changed
    reject "accepted changed ${op% target}" linked changed
done

# Check the actual launcher and diagnostics using authenticated file
# readers. An unrelated error must not count as a rejected mutation.
export MODEL_STORAGE="$bin"
driver=$here/../vector_storage.sh
sh "$driver" --controls >report
printf '{\n  "rejected_pins": 4\n}\n' | cmp - report
echo changed >input
ln -s input symlink
reject 'wrong input' source input snapshot
reject 'invalid input' source symlink snapshot
test ! -e snapshot
reject 'wrong input' audit input input input input
reject 'wrong input' both input input input input input
reject 'wrong input' perturb input input input 1
reject 'wrong input' link-log input input input input
refuse() {
    if sh "$driver" "$@" >out 2>err; then exit 1; fi
    test ! -s out
    test -s err
}
refuse
refuse --controls --model input
refuse --controls --object input --support input
refuse --controls --object input --support input --link input --link input
refuse --controls --object input --support input --link input
refuse --object input --support input --link input --model input
refuse --link input --link input --link input
echo 'Checked linked address pairs, graph projections and storage controls'
