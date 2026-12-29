#!/bin/sh
# Test the native write windows without needing an Apple image or Lean.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    bin=$tmp/target/debug/guard_windows
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$tmp"
reject() {
    rc=0
    "$@" >bad 2>error || rc=$?
    test "$rc" = 1
    test ! -s bad
    grep -q 'invalid SHA write windows' error
}
finalizer() {
    "$bin" final "$1" "$2" "$here/Final.lean.inc" "$here/Final.json.in" \
        "$here/Padding.lean.inc" "$here/ZeroControl.lean.inc"
}
digest() {
    "$bin" digest "$1" "$2" "$here/Digest.lean.inc" "$here/Digest.json.in" \
        "$here/Output.lean.inc" "$here/Private.lean.inc" "$here/LoanControl.lean.inc"
}

# The padding call at 552 targets 1024. Its first range has the higher end.
cat >zero.hex <<'HEX'
1f2003d51f2003d51f2003d51f2003d5
1f2003d51f2003d51f2003d51f2003d5
000500911f2003d5760000941f2003d5
1f2003d51f2003d5
HEX
xxd -r -p zero.hex >zero
jq -n '{name:"sha2::finalize",depth:160,fid:9,seen:[range(13)],zeros:[1024],
       site:{start:512,failure:564,frameDepth:16,fp_offset:-40},cases:[{tag:0,failed:[],events:[
          [528,"store","stack",-160,32],[552,"bzero","stack",-127,63],
          [552,"bzero","stack",-120,48],[560,"store","out",0,32]]}]}' >final
finalizer final zero >packet
jq -e '(.[0]|contains("theorem paddingTarget_sha2") and contains("theorem mutatedBzeroOverlaps"))
       and (.[1].cases[0]|.distinct_write_ranges==4 and (.windows|length)==3
          and .windows[1]=={pc:552,kind:"bzero",region:"stack",offset:-127,size:63})
       and .[2].pc==544 and .[2].call==552' packet >/dev/null
for edit in '.zeros=[]' 'del(.seen[3])' '.site.failure=556' '.cases[0].tag=1' \
            '.cases[0].events|=reverse' '.cases[0].events|=map(select(.[1]!="bzero"))'; do
    jq "$edit" final >changed
    reject finalizer changed zero
done
sed 's/00050091/1f2003d5/' zero.hex | xxd -r -p >changed
reject finalizer final changed

# Preserve repeated stores in the report but emit a single Lean range
# for the two identical destination windows.
cat >wrapper.hex <<'HEX'
1f2003d5091540921f2003d5ca6a2938
1f2003d51f2003d51f2003d51f2003d5
e80313aa770000941f2003d51f2003d5
HEX
xxd -r -p wrapper.hex >wrapper
jq -n '{name:"sha2::digest",depth:288,fid:10,site:{start:512,frameDepth:16,fp_offset:-56},
       cases:[{tag:0,good:true,capacity:32,mask:[516,2453673225,524,942238410,-144],events:[
          [524,"indexed stream byte","stack",-144,64],[528,"store","stack",-288,16],
          [532,"store","stack",-288,16],[548,"finalizer","out",0,32]]}]}' >data
digest data wrapper >packet
jq -e '(.[0]|contains("[⟨.result,0,32⟩,⟨.stack,-288,16⟩,⟨.stack,-144,64⟩]")
               and contains("theorem changedFinalLoan"))
       and (.[1].cases[0].writes|length)==4 and .[2].pc==544 and .[2].call==548' packet >/dev/null
jq '.name="sha256::schema_hash" | .cases[0].capacity=16 |
    .cases[0].events[-1]=[548,"finalizer","stack",-208,32]' data >schema
digest schema wrapper >packet
jq -e '(.[0]|contains("Trace top top 288")) and .[1].cases[0].result_write_bytes==0 and .[2]==null' packet >/dev/null
for edit in '.cases[0].mask[0]+=4' '.cases[0].mask[3]+=4' '.cases[0].capacity=31' \
            '.cases[0].good=false' 'del(.cases[0].events[-1])' '.cases[0].events[0][0]=500'; do
    jq "$edit" data >changed
    reject digest changed wrapper
done
sed 's/e80313aa/1f2003d5/' wrapper.hex | xxd -r -p >changed
reject digest data changed
echo 'Checked padding envelopes, distinct digest ranges, two control edits and 14 refusals.'

text_guard() {
    "$bin" text "$1" "$2" "$here/Text.lean.inc" "$here/TextFixture.lean.inc" "$here/Text.json.in"
}
for unit in public fixture; do
    jq --arg unit "$unit" '.[$unit]+{sites,memory_sites}' "$here/text.json" >"$unit.json"
    xxd -r -p "$here/text-$unit.hex" >"$unit.code"
    text_guard "$unit.json" "$unit.code" >"$unit.packet"
    for edit in '.memcpy[0]+=4' '.depths[20]=0' '.site.fp_offset=8'; do
        jq "$edit" "$unit.json" >changed
        reject text_guard changed "$unit.code"
    done
done
jq -e '(.[0]|contains("theorem publicTextEveryZero")) and .[1].depth==65584 and
    .[1].writes[12].window==["result",65535,1] and (.[1].writes|length)==14' public.packet >/dev/null
jq -e '(.[0]|contains("theorem changedSuffixHits")) and .[1].depth==131200 and
    .[1].mutation.pc==41592 and (.[1].writes|length)==29' fixture.packet >/dev/null
for edit in '.memory_sites[0].bytes-=1' 'del(.sites[0])' '.sites[1].target+=4' \
            '.sites[2].frame+=16' '.sites[3].callee="unknown"'; do
    jq "$edit" fixture.json >changed
    reject text_guard changed fixture.code
done
echo 'Checked both Text entries, 43 write sites and 11 refusals.'
