#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" -eq 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    bin=$work/target/debug/simd_trials
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$work"
refuse() {
    rc=0
    "$bin" "$@" > partial 2> log || rc=$?
    test "$rc" = 1
    test ! -s partial
    test -s log
}
# Digests from the independent instruction interpreter, including the
# count, code words, reset state and all 111 words after each step.
check() {
    want=$1
    shift
    "$bin" "$@" > out
    test "$(shasum -a 256 out | cut -d' ' -f1)" = "$want"
}
check 40c4bf0dae33845ff05a496d4041edc63e6ffaf6107ffc25d9989c671a4c8840 seeds
mv out seeds
i=0
for want in 22b025167f6bc96194d801902c190a04a40bff7b9a4919dab9fbee179ad5e9e2 \
            1a8f86a104c46ca80389214fa36afdb90a1f337e70d92237cc9f28802b03b6a5 \
            cb9b9646b5022a58f9d66a7e1ba84e4fd2555769486f235be3e44255f10a0d6d \
            3a4321b9ac00ec3765b94cd740225dddca07b261652147b71652b6360440c5b3; do
    dd if=seeds of=start bs=120 count=1 skip="$i" 2>/dev/null
    dd if=seeds of=last bs=120 count=1 skip="$((3-i))" 2>/dev/null
    {
        cat start
        printf '2084224e000000003300000000000000' | xxd -r -p
        cat start
        printf '3020221e000000007b00000000000000' | xxd -r -p
        cat last
    } > request
    check "$want" program request
    i=$((i+1))
done
printf '2084224e000000007e02000000000000' | xxd -r -p > exception.bin
check a915b88493c2efd3dc10710770a92e72adfec278904e453891902dda76305b23 invalid exception.bin
check 0fa6bb1aa45be0b87f237cc9c9694a303df8465f3447378697c0b51a3c1b6127 disabled exception.bin
printf '2084224e3020221e30e4221e' | xxd -r -p > opcodes
asm=$here/observer.s.in
host=$here/observer.c.in
check 204db566b118b45b3dea2c6b7fc5b1306ea91073af28e36fb81631d21def8862 observer opcodes "$asm" "$host"
refuse observer opcodes "$host" "$asm"
printf '2184224e' | xxd -r -p > destination
refuse observer destination "$asm" "$host"
refuse observer seeds "$asm" "$host"
refuse program exception.bin
refuse invalid request
head -c 391 request > short
refuse program short
printf '00000000010000000000000000000000' | xxd -r -p > wide
refuse disabled wide
cat start wide last > bad
refuse program bad
# An all-zero seed takes 15 setup instructions, then six per row.
dd if=/dev/zero of=full bs=1 count=$((120+82*136)) 2>/dev/null
"$bin" program full > out
test "$(wc -c < out)" -eq $((508*892))
dd if=/dev/zero bs=136 count=1 2>/dev/null >> full
refuse program full
echo 'Matched AdvSIMD observer sources, four full state traces, traps and program bounds.'
