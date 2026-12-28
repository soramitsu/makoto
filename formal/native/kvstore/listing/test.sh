#!/bin/sh
# Synthetic Mach-O layout from the native reader and two tool listings.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
if test "$#" = 0; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    bin="$work/target/debug/listing"
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$work"
# These are the bytes addressed by the layout, not a runnable file.
xxd -r >data <<'HEX'
00000000: 5f5f 5445 5854
00000010: 5f5f 4441 5441 5f43 4f4e 5354
00000020: 5f5f 7465 7874
00000030: 5f5f 7374 7562 73
00000040: 5f5f 636f 6e73 74
00000050: 5f5f 6373 7472 696e 67
00000060: 5f5f 676f 74
00000080: fa67 bba9 ff63 00f9 1300 00b0
00000090: 0002 1fd6
000000b7: 00
HEX
cat >layout <<'JSON'
{"entry":128,"segments":[[0,4096,164,0,164,5,5],[16,8192,16,168,16,3,3]],
 "sections":[[0,32,4224,12,128,1],[0,48,4240,4,144,1],[0,64,4248,8,152,1],
             [0,80,4256,4,160,1],[1,96,8192,16,168,1]]}
JSON
cat >fixups <<'FIX'
   -fixups:
    __DATA_CONST __got 0x2000 bind libSystem/_free
    __DATA_CONST __got 0x2008 bind libSystem/___stdoutp
FIX
cat >asm <<'ASM'
Disassembly of section __TEXT,__text:
0000000000001080 <_main>:
1080: a9bb67fa   stp x26, x25, [sp, #-0x50]!
1084: f90063ff   str xzr, [sp, #0xc0] ; comment
1088: b0000013   adrp x19, 0x2000 <_free>
0000000000001090 <__stubs>:
1090: d61f0200   br x16
ASM
"$bin" data layout fixups asm >result
jq -e '.entry == 4224 and .imports==[[8192,"_free"],[8200,"___stdoutp"]] and
    .symbols==[["_main",4224],["__stubs",4240]] and
    .code==[[4224,"stp",["x26","x25","[sp, #-0x50]!"]],[4228,"str",["xzr","[sp, #0xc0]"]],
            [4232,"adrp",["x19","0x2000"]],[4240,"br",["x16"]]]' result >/dev/null
deny() {
    if "$bin" data "$@" >out 2>err || test -s out; then
        echo "accepted invalid listing $*" >&2
        exit 1
    fi
    grep -q 'invalid store listing' err
}
for edit in '.segments[0][6]=7' '.sections[0][5]=0' '.entry+=4' '.sections[1][4]=182'; do
    jq "$edit" layout >changed
    deny changed fixups asm
done
for edit in 's/0x2008/0x02000/' '/_free/d' 's/libSystem/other/' 's/__got/__bad/'; do
    sed "$edit" fixups >changed
    deny layout changed asm
done
for edit in '/^1090:/d' 's/b0000013/b0000014/' 's/1084:/01080:/' 's/<_main>/<other>/'; do
    sed "$edit" asm >changed
    deny layout fixups changed
done
echo "listing passed"
