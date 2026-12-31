#!/bin/sh
# The small observation tests the renderer independently of Lean.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    bin=$tmp/target/debug/sha_ranks
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$tmp"
reject() {
    rc=0
    "$@" >bad 2>error || rc=$?
    test "$rc" = 1
    test ! -s bad
    grep -q 'invalid SHA control projection' error
}
rounds() {
    "$bin" rounds "$1" "$2" "$here/../FixedRounds.lean.inc" "$here/Compressor.lean.inc" \
        "$here/Rounds.json.in" "$here/Compressor.json.in"
}
loops() {
    "$bin" loops "$1" "$2" model "$here/Loop.lean.inc" "$here/Loops.json.in" \
        "$here/Site.json.in" "$here/Forged.lean.inc"
}
cost() {
    "$bin" cost "$1" "$2" "$here/../StreamBounds.lean.inc" "$here/Bound.lean.inc" \
        "$here/Cost.json.in" "$here/CostSite.json.in"
}
finalize() {
    "$bin" final "$1" "$2" "$here/../FinalizeProgress.lean.inc" "$here/Finalize.lean.inc" \
        "$here/Finalize.json.in" "$3" "$4"
}
# Synthetic backedges of displacement -1 give two words per extra round.
jq -n '{image_sha256:("0"*64),modules:["sha2","sha512"],
        units:[{name:"sha2",pc:64,size:16},{name:"sha512",pc:128,size:20}]}' >spec
echo 1f2003d5e1ffff54e1ffff54c0035fd6 | xxd -r -p >small
echo 1f2003d5e1ffff54e1ffff54e1ffff54c0035fd6 | xxd -r -p >large
cat small large >machine
rounds spec machine >packet
jq -e '.[1].entries | .["sha2::compress"].instructions_including_ret==224 and
       .["sha512::compress"].instructions_including_ret==543' packet >/dev/null
jq -rj '.[0][0][1]' packet >source
jq '.modules=["sha2"]' spec >changed
reject rounds changed machine
echo 1f2003d501000054e1ffff54c0035fd6 | xxd -r -p >changed
cat large >>changed
reject rounds spec changed

# Two linked calls to the 224-instruction routine, followed by RET.
jq '.[1]|{image_sha256,start:256,starts:[64,256],imports:[],stops:[],probes:[],
          callee:.entries["sha2::compress"]}' packet >context
echo d0ffff97cfffff97c0035fd6 | xxd -r -p >body
finalize context body small source >final
jq -e '.[1].complete_instruction_bound==451 and .[1].compressor_calls==[256,260]' final >/dev/null
reject finalize context body large source
reject finalize context body small machine
echo d0ffff97cfffff9700000014 | xxd -r -p >cycle
reject finalize context cycle small source
echo d0ffff97cfffff9700000094 | xxd -r -p >unknown
reject finalize context unknown small source

# Include every production loop and fixture limit. The target is fixed
# while each call's PC-relative displacement depends on its own address.
jq -n '
    (["sha2::update","sha2::digest","sha2::digest224","sha512::update",
      "sha512::digest","sha256::schema_hash","sha512::update_prefix"] |
      map([.,0])) +
    ([55,56,63,64,65,128] | map(["sha2::known_answers_and_padding",.])) +
    [["sha2::incremental_across_blocks",63],["sha512::split_message_and_bad_width",127]] |
    to_entries | map({name:.value[0],limit:.value[1],pc:(256+32*.key),size:24}) |
    {image_sha256:("0"*64),targets:[64,128],units:.}
' >inventory
{ echo 'import Flow'; cat "$here/../compose_sha_loops.lean.inc"; } >model
little() {
    printf '%02x%02x%02x%02x' "$(($1 & 255))" "$((($1 >> 8) & 255))" \
        "$((($1 >> 16) & 255))" "$((($1 >> 24) & 255))"
}
jq -r '.units[] | [.name,.limit,.pc] | @tsv' inventory >records
while read -r caller limit addr; do
    case $caller in sha512::*) target=128 ;; *) target=64 ;; esac
    if [ "$limit" = 0 ]; then printf 000000f1; else printf 00000091; fi
    little "$((limit << 10))"
    printf 1f2003d5
    call=$((0x94000000 | (((target-addr-12)/4) & 0x3ffffff)))
    little "$call"
    little "$call" >>calls.hex
    printf 080080d2fbffff17
done <records >text.hex
xxd -r -p text.hex >text
xxd -r -p calls.hex >calls
loops inventory text >proof
jq -e '(.[1].sites|length)==15 and (.[0]|contains("theorem noBound "))' proof >/dev/null
jq '.units[0].name="sha2::digest"' inventory >changed
reject loops changed text
sed 's/080080d2/08008052/' text.hex | xxd -r -p >changed
reject loops inventory changed
sed 's/fbffff17/00000014/' text.hex | xxd -r -p >changed
reject loops inventory changed

jq --slurpfile loops proof '.[1]+{sites:$loops[0][1].sites}' packet >join.json
cost join.json calls >composed
jq -e '.[1].sites | .[0].inclusive_instruction_bound=="(13*n+11)*225" and
       .[14].inclusive_instruction_bound=="(14*(127-n)+11)*544"' composed >/dev/null
jq '.sites[2].compressor=128' join.json >changed
reject cost changed calls
jq '.sites[0].max_caller_instructions="1"' join.json >changed
reject cost changed calls
reject cost join.json body

# Use 2^64 for each callee bound. Keep the large decimals outside jq's
# numeric conversion when constructing inputs and checking the results.
fixtures() {
    "$bin" fixtures "$1" "$2" "$here/Fixtures.lean.inc" "$here/Fixture.lean.inc" \
        "$here/Fixtures.json.in" "$here/Fixture.json.in"
}
jq -n '
    "sha2::sha224_known_answer" as $a |
    "sha256::schema_digest_block_boundaries" as $b |
    {image_sha256:("0"*64),starts:[64,128,256,512],imports:[],stops:[],probes:[],
     entries:{"sha2::digest224":{pc:64,inclusive_u64_instruction_bound:"BIG"},
              "sha256::schema_hash":{pc:128,inclusive_u64_instruction_bound:"BIG"}},
     units:[{name:$a,pc:256,size:8},{name:"sha2::digest224",pc:64,size:16},
            {name:$b,pc:512,size:24},{name:"sha256::schema_hash",pc:128,size:20}],
     transfers:([[256,64,$a]]+[range(512;532;4)|[.,128,$b]])}
     | .loans=[.transfers[]|[.[0],"True"]]
' >sample
sed 's/"BIG"/18446744073709551616/g' sample >observations
echo d0ffff97c0035fd6 | xxd -r -p >one
for pc in 512 516 520 524 528; do
    little "$((0x94000000 | (((128-pc)/4) & 0x3ffffff)))"
done >five.hex
echo c0035fd6 >>five.hex
xxd -r -p five.hex >five
cat one small five large >linked
fixtures observations linked >result.json
grep -q '"instruction_bound_including_ret":18446744073709551618,' result.json
grep -q '"instruction_bound_including_ret":92233720368547758086,' result.json
for edit in 'del(.loans[1])' 'del(.transfers[4])' '.transfers+=[.transfers[1]]' \
            '.entries["sha2::digest224"].pc=128'
do
    jq "$edit" sample | sed 's/"BIG"/18446744073709551616/g' >changed
    reject fixtures changed linked
done
sed 's/"BIG"/340282366920938463463374607431768211455/g' sample >changed
reject fixtures changed linked

# CBZ at +4 guards the phase. Its exit at +76 calls the finalizer.
# The synthetic projections exercise the exact u64-count bound even
# though the resulting instruction count is larger than 2^64.
entries() {
    "$bin" entries "$1" "$2" "$here/Entries.lean.inc" "$here/Entry.lean.inc" \
        "$here/Entries.json.in" "$here/Entry.json.in" "$here/../ShaEntryProgress.lean.inc"
}
digest() {
    "$bin" digest "$1" "$2" "$here/Digest.lean.inc" "$here/Entry.lean.inc" \
        "$here/Digest.json.in" "$here/Entry.json.in" "$3"
}
jq -n '
    ["sha2::update","sha512::update","sha2::digest","sha2::digest224","sha256::schema_hash",
     "sha512::update_prefix","sha512::digest"] | to_entries |
    map((512+128*.key) as $pc | (.value|startswith("sha512::")) as $wide |
        {pc:$pc,size:84,compressor_size:(if $wide then 20 else 16 end),
         site:({caller:.value,mode:"countdown",byte_phase_entry_pc:($pc+32),exit_pc:($pc+76),
               compressor_pc:($pc+64),counter_register:24} +
              (if $wide then {compressor:128,callee_name:"sha512::compress",callee_instructions:543}
               else {compressor:64,callee_name:"sha2::compress",callee_instructions:224} end))}) |
    {image_sha256:("0"*64),starts:([64,128,256]+map(.pc)),imports:[],stops:[],probes:[],
     finalizer:{entry:"sha2::finalize",pc:256,complete_instruction_bound:451,image_sha256:("0"*64)},
     prefix:true,final_size:12,units:.}
' >whole
jq '.units=.units[:6]' whole >six
jq '.units=.units[6:] | .finalizer.entry="sha512::finalize"' whole >wide
jq '{image_sha256,sites:[{caller:"sha512::digest",callee:"sha512::finalize",target:256,pc:1356,
                          domains:[range(4)|{tag:.,output_capacity:"cap"}]}]}' wide >domains
for group in six wide; do
    cp body "$group.code"
    jq -r '.units[]|[.pc,.site.compressor]|@tsv' "$group" >records
    while read -r pc target; do
        {
            for word in 0xf9403016 0xb4000254 0x924016c8 0x910083f7 0xaa1403f8 0x14000003 \
                        0xf1000718 0x54000180 0x92401509 0x384016aa 0x38296aea 0x91000508 \
                        0xf101011f 0x54ffff21 0x910003e0 0x910083e1; do little "$word"; done
            little "$((0x94000000 | (((target-pc-64)/4) & 0x3ffffff)))"
            little 0xd2800008
            little 0x17fffff4
            little "$((0x94000000 | (((256-pc-76)/4) & 0x3ffffff)))"
            little 0xd65f03c0
        } >caller.hex
        xxd -r -p caller.hex >>"$group.code"
        if [ "$target" = 64 ]; then cat small; else cat large; fi >>"$group.code"
    done <records
done
entries six six.code >whole-result
jq -e '(.[1].entries|length)==6 and .[1].entries["sha2::update"].header_words==5' whole-result >/dev/null
grep -q '"inclusive_u64_instruction_bound":53956726415600438476809,' whole-result
digest wide wide.code domains >digest-result
grep -q '"inclusive_u64_instruction_bound":130455374089273949027723,' digest-result
jq -e '.[1].entries["sha512::digest"].typed_finalizer_call==1356' digest-result >/dev/null
for mutation in '.units[0].site.exit_pc+=4' '.units[1].site.caller="sha512::update_prefix"' \
                '.units[3].site.mode="countup"' '.prefix=false' '.finalizer.image_sha256=("1"*64)'; do
    jq "$mutation" six >changed
    reject entries changed six.code
done
for mutation in '.sites[0].pc+=4' '.sites[0].target+=4' 'del(.sites[0].domains[1])' \
                '.sites[0].domains[0].output_capacity=64' '.sites+=.sites'; do
    jq "$mutation" domains >changed
    reject digest wide wide.code changed
done

# The whole-test renderer ties the linked count-up loop and the private
# writes to the same closed Unit routine. The seed precedes 14 loop words.
closed() {
    "$bin" closed "$1" "$2" "$here/Closed.lean.inc" "$here/ClosedPhase.lean.inc" "$here/Closed.json.in" \
        "$here/ClosedCompressor.lean.inc" "$here/ClosedChild.lean.inc" "$here/ClosedFinal.lean.inc" "$3"
}
cat >stores <<'LEAN'
def writes4_0 : List Store := [(-16, -8, 8)]
def writes4 : List Store := writes4_0
LEAN
jq -n '
    {name:"sha2::incremental_across_blocks",fid:4,pc:512,unit:true,frame:"def f := ()",constants:"def env := ()",
     fn:{params:[],test:true,effects:[],requires:[],ret:"Unit"},depths:[range(17)|16],writes:[[-16,-8,8]],
     calls:[{name:"sha2::compress",bits:32,pc:64,size:16}],owned:[],loans:[],
     graph:([range(16)|["next",[516+4*.]]]+[["return",[]]]),
     sites:[{mode:"countup",byte_phase_entry_pc:532,exit_pc:576,exclusive_limit:63,counter_register:20,
             compressor_pc:564,compressor:64,callee_instructions:2945}]}
    | .graph[13]=["call",[64,568]]
' >closed-spec
{
    little 0xd2800014
    little 0x14000004
    for i in 2 3 4 5 6 7 8 9 10 11 12; do little 0xd503201f; done
    little "$((0x94000000 | (((64-564)/4) & 0x3ffffff)))"
    little 0xd503201f
    little 0xd503201f
    little 0xd65f03c0
} >closed.hex
xxd -r -p closed.hex >closed.code
cat small >>closed.code
closed closed-spec closed.code stores >closed-result
jq -e '.[1].phases["512"].inclusive_cost==(14*63+11)*2946+2 and
       .[1].instruction_bound_including_ret==.[1].phases["512"].inclusive_cost+1 and
       (.[0]|contains("rejectsSeed512"))' closed-result >/dev/null
for mutation in '.fn.effects=["io"]' '.writes[0][1]=-4' '.depths[4]=32' '.unit=false' \
                '.sites[0].counter_register=19' '.graph[16]=["next",[520]]' '.graph[16]=["next",[512]]'; do
    jq "$mutation" closed-spec >changed
    reject closed changed closed.code stores
done
sed '1d' stores >changed
reject closed closed-spec closed.code changed

# A small control-only finalizer at 4096. Tag widths determine the
# number of eight-byte groups and the optional four-byte tail. Keep
# the observed paths independent of decoding the synthetic branches.
wide() {
    "$bin" "$1" "$2" "$3" "$here/$4.lean.inc" "$here/Trail.lean.inc" "$here/$4.json.in" \
        large "$5" "$here/../sha512_final_progress.lean.inc" "$here/../sha512_final_progress_cert.lean.inc"
}
jq -n '
    def observed($n;$r):
        [range(0;20)] +
        (if $r==0 then [20] else
            [56] + [range(if $r<=112 then 60 else 57 end;145)] +
            [range(0;($n/8|floor)) | 145,146] + [147,148] +
            (if $n%8==0 then [] else [range(149;158)] + [range(0;4)|158,159,160,161] end) +
            [range(162;168)]
         end) + [range(168;175)];
    {image_sha256:("0"*64),pc:4096,callee:2048,table:8192,starts:[2048,4096],probes:[],
     imports:[1024,1280],stops:[1280],symbols:[[1024,"_bzero"],[1280,"___stack_chk_fail"]],
     traces:[(48,64,28,32) as $n | range(0;129) as $r |
             [observed($n;$r), (if $r==0 then 0 elif $r<=112 then 1 else 2 end)]]}
' >wide-spec
echo 300000000000000040000000000000001c00000000000000 | xxd -r -p >widths
i=0
while [ "$i" -lt 176 ]; do
    case $i in
        15) word=0xb0000000 ;;
        16) word=0x91000129 ;;
        19) word=$((0x54000000 | ((56-i)<<5))) ;;
        20) word=$((0x14000000 | (168-i))) ;;
        56) word=$((0x54000000 | ((60-i)<<5))) ;;
        59|101) word=$((0x94000000 | ((512-1024-i) & 0x3ffffff))) ;;
        88) word=$((0x94000000 | ((256-1024-i) & 0x3ffffff))) ;;
        145) word=0xd100214a ;;
        146) word=0x54ffffe1 ;;
        148) word=$((0x54000000 | ((162-i)<<5))) ;;
        161) word=0x54ffffa1 ;;
        168) word=$((0x54000001 | ((175-i)<<5))) ;;
        174) word=0xd65f03c0 ;;
        175) word=$((0x94000000 | ((320-1024-i) & 0x3ffffff))) ;;
        *) word=0xd503201f ;;
    esac
    little "$word"
    i=$((i+1))
done >wide.hex
xxd -r -p wide.hex >wide.code
wide wide wide-spec wide.code Wide widths >wide-out
jq -e '.[1].concrete_control_classes==48 and .[1].mutation.vector_counter==56 and
       .[1].compressor_calls==[4332,4500] and (.[0]|contains("theorem mutationNeverReturns"))' wide-out >/dev/null
wide rebind wide-spec wide.code Rebound widths >transport
jq -e '.[1].full_sha_interpreter_cases==516 and .[1].width_table==8192 and
       (.[0]|contains("theorem sameControl"))' transport >/dev/null
for mutation in '.traces[515][1]=1' '.traces[130][0][1]=3' '.traces|=.[1:]' '.table+=8'; do
    jq -c "$mutation" wide-spec >changed
    reject wide wide changed wide.code Wide widths
    reject wide rebind changed wide.code Rebound widths
done
reject wide wide wide-spec wide.code Wide large
reject wide rebind wide-spec body Rebound widths
echo 'Checked all ten SHA proof modes, 516 finalizer paths and 45 refusals.'

# Exercise the host across a full unnamed function and two named ranges.
# Use the two independently prepared reports as inputs to the join.
mkdir -p host/out
cd host
printf '\037\040\003\325' >stub
cat stub ../machine >code
cp code image
printf '%s\n' '{"fns":[{"name":{"module":"sha2","name":"compress"}},{"name":{"module":"sha512","name":"compress"}}]}' >core
printf '%s\n' '[[0,64,4,16],[1,80,20,20]]' >ranges
printf '%s\n' '{"base":60,"functions":[[60,4],[64,16],[80,20]]}' >layout
"$bin" linked names >names
jq -e '.==[[64,16,"sha2::compress"],[80,20,"sha512::compress"]]' names >/dev/null
jq '{names:.,targets:[[64,32],[80,64]]}' names >bindings
"$bin" linked loops >request
head -n 1 request >metadata
jq -e '.targets==[64,80] and .units[0].name=="" and .units[1].pc==64 and .units[2].size==20' metadata >/dev/null
tail -n +2 request >raw
cmp raw code
cp "$here/../FixedRounds.lean.inc" out/FixedRounds.lean
for action in sha2 sha512 rounds; do
    "$bin" linked "$action" >request
    head -n 1 request >metadata
    tail -n +2 request >raw
    rounds metadata raw >proposal
    "$bin" linked report >receipt
    case "$action" in
        sha2) cmp raw ../small; cp receipt small ;;
        sha512) cmp raw ../large; cp receipt large ;;
        rounds) cmp raw ../machine; cp receipt out/fixed-rounds.json ;;
    esac
done
"$bin" linked join >combined
cmp combined out/fixed-rounds.json
jq -erj '.[0][0][1]' proposal >out/CompressorSha2.lean
jq -erj '.[0][1][1]' proposal >out/CompressorSha512.lean
cp large saved
jq '.domain="other"' saved >large
reject "$bin" linked join
jq '.entries["other"]=.entries["sha512::compress"]' saved >large
reject "$bin" linked join
cp saved large
printf 'changed' >>out/FixedRounds.lean
reject "$bin" linked join
cp "$here/../FixedRounds.lean.inc" out/FixedRounds.lean
printf 'changed' >>image
reject "$bin" linked join
cp code image
echo '[[0,64,4,12],[1,80,20,20]]' >ranges
"$bin" linked names >names
reject "$bin" linked rounds
echo '[[0,64,4,16],[1,64,4,16]]' >ranges
reject "$bin" linked names
reject "$bin" linked unknown
reject "$bin" linked report extra
# A closed caller without compressor calls carries no frame. The graph
# and stack interpreter receive different representations of imports.
echo '{"name":"test","start":64,"fid":0,"site":null,"depth":0}' >job
echo '{"imports":[[140,"_exit"]],"starts":[60,64,80],"probes":[]}' >environment
echo '{"base":60,"functions":[[60,4],[64,16],[80,20]],"imports":[140],"fatal":[140],"probes":[]}' >layout
cp bindings compressors
echo '[["return",[]]]' >graph
"$bin" linked-closed frame >observed
test "$(cat observed)" = null
"$bin" linked-closed writes >observed
jq -e '.=={fid:0,start:64,site:null,depth:0}' observed >/dev/null
"$bin" linked-closed stack >observed
jq -e '.start==64 and .imports==[[140,"_exit"]]' observed >/dev/null
"$bin" linked-closed edges >request
head -n 1 request >metadata
jq -e '.start==64 and .imports==[140] and .stops==[140]' metadata >/dev/null
echo '[["call",[]]]' >graph
reject "$bin" linked-closed frame
reject "$bin" linked-closed jobs
# The width table cannot be read until a full SHA-512 finalizer is linked.
echo '[[64,16,"sha512::finalize"],[80,20,"sha512::compress"]]' >names
reject "$bin" linked-wide widths
reject "$bin" linked-wide dependencies
echo '[null,{"entries":{"t":1151556445545392469180866}}]' >proposal
"$bin" linked display >observed
test "$(cat observed)" = "{'t': 1151556445545392469180866}"
echo 'Checked separate compressor reports, joined proof hashes, linked caller inputs and 12 host refusals.'
