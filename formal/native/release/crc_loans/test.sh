#!/bin/sh
# Exercise the transfer decoder in both directions and make declaration
# order differ from address order. These tiny bodies test rendering only.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/crc-loans.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cp -R "$here/src" "$here/Kamotsu.toml" "$tmp/"
cd "$tmp"
"${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
check=./target/debug/crc_loans
header="$here/../checksum_domains.lean.inc"
digest() { shasum -a 256 | cut -d ' ' -f1; }
reject() {
    if "$check" "$@" >partial 2>err || [ -s partial ]; then
        echo "unexpected CRC loan acceptance $*" >&2
        exit 1
    fi
}
# A B at the helper's own entry is an internal loop. A BL is a call.
printf '\003\000\000\224\002\000\000\224\001\000\000\224\000\000\000\024' >image
printf '\377\377\377\027\376\377\377\227\375\377\377\227\374\377\377\227' >>image
cat >layout <<'JSON'
{"functions":[[4096,0,4],[4100,4,4],[4104,8,4],[4108,12,4],[4112,16,4],[4116,20,8],[4124,28,4]],
 "entries":[[0,4096],[1,4100],[2,4104],[5,4124],[3,4112],[4,4116]],"target":4108}
JSON
jq -nc '{fns:(["seal_frame","write_frame","open_frame","crc64_xz","checksum_and_alignment","rejects_malformed_frames"]
         | map({name:{module:"frame",name:.}}))}' >core
jq -nc 'def branch: {paths:7,cnf:("a"*64),lrat:("0"*64)};
    {seal_frame:branch, write_frame:branch, open_frame:branch,
     checksum_and_alignment:{claim:"theorem closed4 : True := by trivial",calls:[[4116,32,12,7]],visited:[4116]},
     rejects_malformed_frames:{claim:"theorem closed5 : True := by trivial",calls:[[4124,16,8,8]],visited:[4124]}}' >trace
printf 'theorem crcLoan : True := by trivial\n' >goal
printf 'def checkCoreAxioms := true\n' >audit
"$check" inventory image layout core >sites
jq -e '.crc64_xz == [[4112,402653183]] and .checksum_and_alignment == [[4116,2550136830],[4120,2550136829]]
       and (map(length)|add) == 7' sites >/dev/null
"$check" domains image layout core trace "$header" >packet
head -n1 packet >report
jq -e '.target==4108 and (.sites|map(.pc))==[4096,4100,4104,4112,4116,4120,4124] and
    .sites[1].effect=="disjoint copy" and .sites[4].displacement==12 and
    .sites[5].effect=="unreachable on closed path" and .sites[6].count==8' report >/dev/null
# Generated independently with the scalar reference.
test "$(jq -cS . report | digest)" = dc9c6fb8c5e79bc596ba7d83a6a885e9e1ef999f50e47d05debd7a3def0911fa
test "$(tail -n+2 packet | digest)" = 1edbde878f52233d34a1ab4f6d0f389a82a174056d4be241911e4cf58dd8b334
for name in seal_frame write_frame open_frame; do
    "$check" "$name" goal audit >proof
    want=e79c50faa34069a0b708ee4c4b42e10827ba54cefe62cccbbd6dea194ca34f96
    if [ "$name" = write_frame ]; then want=4fb44aa6c6f9dbb910efa1686a9a5589250900abb1fb4b4115b53c0d95a07ec6; fi
    test "$(digest <proof)" = "$want"
done
reject inventory image layout core extra
reject crc64_xz goal audit
reject write_frame audit goal
for edit in '.entries|=.[1:]' '.functions[0][2]=3' '.functions[2][0]=4100' '.target=4109' '.functions[6][1]=32'; do
    jq "$edit" layout >bad
    reject inventory image bad core
done
jq '.fns[2].name.module="other"' core >bad
reject inventory image layout bad
grep -Fxq 'unsupported CRC64 caller' err
jq '.fns[2].name.name="other"' core >bad
reject inventory image layout bad
grep -Fxq 'incomplete caller set' err
cp image altered
printf '\224' | dd of=altered bs=1 seek=15 conv=notrunc 2>/dev/null
reject inventory altered layout core
cp image altered
printf '\227' | dd of=altered bs=1 seek=19 conv=notrunc 2>/dev/null
reject domains altered layout core trace "$header"
grep -Fxq 'expected one CRC tail' err
for edit in '.checksum_and_alignment.visited+=[4120]' '.checksum_and_alignment.visited=[]' \
            '.rejects_malformed_frames.calls[0][2]=7' '.rejects_malformed_frames.calls[0][3]=0' \
            '.checksum_and_alignment.calls[0][1]=11' '.checksum_and_alignment.calls+=.checksum_and_alignment.calls' \
            '.checksum_and_alignment.calls+=[[4100,32,16,8]]' '.rejects_malformed_frames.claim="theorem closed4 "' \
            '.write_frame.paths=0' '.open_frame.cnf="bad"' '.seal_frame.lrat=("G"*64)'; do
    jq "$edit" trace >bad
    reject domains image layout core bad "$header"
done
