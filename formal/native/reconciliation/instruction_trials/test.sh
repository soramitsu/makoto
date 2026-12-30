#!/bin/sh
# Check both passes against independent Z3 effects and real Sail replies.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$dir/"
    "${KAMOTSU:-kamotsu}" --package "$dir" build >&2
    bin=$dir/target/debug/instruction_trials
else
    bin=$(CDPATH="" cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
digest() {
    if command -v sha256sum >/dev/null; then sha256sum "$1" | cut -c1-64
    else shasum -a 256 "$1" | cut -c1-64
    fi
}

cd "$dir"
prepare() {
    xxd -r -p "$here/fixtures/$1.meta" >program
    xxd -r -p "$here/fixtures/$1.effects" >effects
    gzip -dc "$here/fixtures/$1.gz" >reply
    "$bin" plan program >inputs
    test "$(digest inputs)" = "$2"
    "$bin" steps program effects <reply >requests
    test "$(digest requests)" = "$3"
}
reject() {
    rc=0
    "$bin" steps "$1" "$2" <"$3" >requests 2>errors || rc=$?
    test "$rc" = 1
    if test -n "$4"; then grep -Fq "$4" errors; fi
}
patch_byte() {
    cp "$1" changed
    printf '%b' "$3" | dd of=changed bs=1 seek="$2" conv=notrunc 2>/dev/null
}
# A conditional branch needs two outcomes. BSL has only one, and RET
# has a different target for each trial.
prepare branches be987115cd688f1725b4499189c76ef40dde95283a8a7a8771c91d9142899244 \
    1623cd20f0e61ae26752d2080dbe172a4997164ac0cd078d548bd45ed8388fc8
patch_byte program 25 '\001'
reject changed effects reply 'sample[0]: missed conditional edge'

prepare small 66fad374e6d1334bb0dbb49302d2c96c46558ce9970927d68dec0564c26dec59 \
    9ca425ec6d88ba22e25b14d98be74974e368857e064260913a46a0a4c1c0483f
# Header, count, PC, scalar and vector registers, SP, flags, code and page.
for i in 0 8 16 24 272 280 696 799 800 3216 7311 28519; do
    patch_byte reply "$i" '\377'
    reject program effects changed ''
done
patch_byte reply 8 '\000'
reject program effects changed 'did not execute one instruction'
patch_byte reply 703 '\200'
reject program effects changed 'q25 got '
reject program effects /dev/null 'Sail stopped at entry'
for n in 17 799 803 1000 28519; do
    head -c "$n" reply >changed
    reject program effects changed 'Sail stopped at entry'
done
patch_byte program 13 '\001'
reject changed effects reply 'invalid instruction address'
patch_byte program 34 '\000'
reject changed effects reply 'duplicate instruction address'
patch_byte program 178 '\000'
reject changed effects reply 'unexpected indirect target'
patch_byte effects 1 '\377'
reject program changed reply 'unknown register'
patch_byte effects 10 '\001'
reject program changed reply ''
patch_byte effects 96 '\000'
reject program changed reply 'invalid data address or width'
patch_byte effects 98 '\001'
reject program changed reply 'different lifted input byte'
patch_byte effects 220 '\001'
reject program changed reply 'overlapping stores'
printf '\000' | dd of=changed bs=1 seek=246 conv=notrunc 2>/dev/null
reject program changed reply 'unexpected read after store'
patch_byte effects 106 '\001'
reject program changed reply ''
cp effects changed
printf x >>changed
reject program changed reply ''
head -c 506 effects >changed
reject program changed reply ''
echo 'Matched 58 instruction requests, full Sail replies and both region reports.'
