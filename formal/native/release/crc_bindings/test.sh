#!/bin/sh
# Replay the three archived generators independently of the shell/Python adapters.
set -eu
[ "$#" = 2 ] || { echo 'usage: test.sh SIGNED_IMAGE SIGNED_CORE' >&2; exit 2; }
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/crc-bindings.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cp "$1" "$tmp/image"
cp "$2" "$tmp/core"
cp -R "$here/src" "$here/Kamotsu.toml" "$tmp/"
cd "$tmp"
digest() { shasum -a 256 | cut -d ' ' -f1; }
[ "$(digest < image)" = 7d46fe7a4e7144d98399eb103f6a0c0c2c9e2b92cea69ee861d52e2e8c00848d ]
[ "$(digest < core)" = 0634f9612946ea10e07ad570ba506a08a607c50bd3a64cea68db1776d5713e59 ]
"${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
check=./target/debug/crc_bindings
reject() {
    if "$check" "$@" > partial 2> err || [ -s partial ]; then
        echo "unexpected acceptance of changed CRC inputs" >&2
        exit 1
    fi
}
dd if=image of=prefix bs=1 skip=27264 count=856 2>/dev/null
dd if=image of=tailcall bs=1 skip=26812 count=8 2>/dev/null
echo '[27264,26812,162]' > locations
cat "$here/../crc16_progress.lean.inc" "$here/prefix.lean.inc" > template
"$check" prefix prefix locations template tailcall > certificate
[ "$(tail -n +2 certificate | digest)" = 24af7ae90a72f4c0918f5b59ff4078c996a5991cb67e334a53d1eb3de3fca496 ]
head -n 1 certificate | jq -e '.mutation.pc==27572 and .mutation.modified==1409286152' >/dev/null
echo '[27264,26812,161]' > omitted
reject prefix prefix omitted template tailcall
printf '\010\000\000\124' | dd of=prefix bs=4 seek=77 conv=notrunc 2>/dev/null
reject prefix prefix locations template tailcall
grep -q 'unexpected hardware backedge' err

dd if=image of=wrapper bs=1 skip=20824 count=144 2>/dev/null
jq -cS --arg image "$(digest < image)" '
  {fn:(.fns[74]|{params,ret,ensures}),spec:51,start:20824,dest:42380,size:3936,
   helper:{symbol:"_mk_crc64_xz_copy",image_sha256:$image,function_start:42380,whole_routine_words:984}}' core > facts
"$check" span wrapper facts "$here/span.lean.inc" image > binding
[ "$(tail -n +2 binding | digest)" = d327db527819bf13cc7a0a2ae473d628ba072c731579707b0bd04c9773b2e334 ]
for edit in '.spec=50' '.fn.ret.Int="U32"' '.fn.ensures[0].prop.kind.Binary[0]="Lt"' \
    '.fn.ensures[0].prop.kind.Binary[2].kind.Call[1][0].kind.View.kind.Local=1' \
    '.helper.image_sha256="other"' '.helper.whole_routine_words=983' '.helper.function_start+=4'; do
    jq -cS "$edit" facts > changed
    reject span wrapper changed "$here/span.lean.inc" image
done

# Independent register schedules extracted by crc64_machine on this release.
dd if=image of=helper bs=1 skip=42380 count=3936 2>/dev/null
cat > schedule <<'JSON'
{"blocks":[[true,235,37,97,42,60],[false,675,14,88,42,46]],
 "finals":[[2,580],[4,961]],
 "mini":[[true,false,471,4],[true,true,499,4],[true,false,527,2],[true,true,547,2],[true,false,563,1],[true,true,570,1],
         [false,false,865,4],[false,true,893,4],[false,false,914,2],[false,true,934,2],[false,false,945,1],[false,true,952,1]]}
JSON
"$check" lanes helper schedule "$here/lanes.lean.inc" > decoded
[ "$(digest < decoded)" = 57b6f285bed62179bd0b1fad0ade6aa117a1408f0f8475bcc53f368002054f55 ]
jq '.finals[0][1]=0' schedule > bad
reject lanes helper bad "$here/lanes.lean.inc"
printf '\037\040\003\325' | dd of=helper bs=4 seek=368 conv=notrunc 2>/dev/null
reject lanes helper schedule "$here/lanes.lean.inc"
echo 'Verified CRC16 progress, CRC64 span and physical lane sources and eleven rejection controls.'
