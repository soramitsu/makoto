#!/bin/sh
# Compare the native transport and both independent outcome tables.
set -eu
export LC_ALL=C
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" -eq 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    bin=$tmp/target/debug/concrete_events
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd -P)/$(basename "$1")
fi
cd "$tmp"
reject() {
    if "$bin" "$@" >out 2>err || [ -s out ]; then echo "accepted $*" >&2; exit 1; fi
    grep -q 'invalid concrete replay' err
}
hash() { shasum -a 256 "$1" | cut -d' ' -f1; }

set -- options --arm arm --packet packet --effects effects --joint joint
"$bin" "$@" --archive saved >options.json
reject "$@" --out dir
reject "$@" --archive here --out dir
reject "$@" --archive here --unknown
reject "$@" --archive here --arm a
reject options --run-ram --memory memory --archive saved --lean-bin tools
reject options --run-arguments --replay replay --arm arm --packet packet --out dir
"$bin" options --run-ram --memory memory --archive saved >/dev/null
"$bin" options --run-arguments --replay replay --arm arm --packet packet --archive saved >/dev/null
"$bin" plugin "$here/../concrete_sail.ml" "$here/../concrete_bank.ml" >plugin.ml
test "$(hash plugin.ml)" = 91a2dda4cd9d18d55a9d2c5d3070744af00d223496b50e883bd9889989c2b6ed
reject plugin "$here/../concrete_bank.ml" "$here/../concrete_sail.ml"
# A full-sized synthetic corpus. A pair has identical input and final
# state. Only the second observed call has the helper trace.
awk 'BEGIN {
    print "generated_c_function,c_positions,call_sites,family_packet" > "targets"
    for (i=2089;i>=0;i--) {
        printf "zexecute_zz%04d,%d,%d,projection only\n",i,(i==0?62:29),(i==0?446:4) > "targets"
    }
    print "outside,1,1,count" > "targets"
    print "AddWithCarry\nCheckSVEEnabled\nNever" > "helpers"
    for (i=0;i<12;i++) print "Feature_" i > "helpers"
    split("-1 1 6 7",tags)
    split("ok Error_ExceptionTaken Error_Undefined Error_Unpredictable",outcomes)
    split("0 1 2 4 5 6 8 9 12 13",modes)
    for (i=1;i<=10;i++) {
        printf "%s",modes[i] > "seeds"
        for (j=0;j<1329;j++) printf " reg v" > "seeds"
        print " ." > "seeds"
    }
    bank=""
    for (j=0;j<109;j++) bank=bank "1 "
    for (i=0;i<4180;i++) {
        k=i%2090
        kind=i%7
        arg="u"
        if (kind==0) arg="i-" k
        if (kind==1) arg=sprintf("b133:%034x",k)
        if (kind==2) arg="t"
        if (kind==3) arg="f"
        if (kind==4) arg="b8:a"
        use=(kind==6 && k!=0 ? 0 : (k==0?2:1))
        code=use ? (k%4)+1 : 1
        tag=tags[code]
        name="Feature_" (k%12)
        helper=code==1 ? "-" : name
        answer=code==1 ? " u" : " fault " tag
        calls=" call " name " 1 " arg answer " . ."
        if (!use) calls=""
        if (k==0) calls=" call CheckSVEEnabled 1 u u . . call AddWithCarry 3 b32:0 b32:0 b1:0 b128:304050607080911 . ."
        suffix=" end " tag " reg PSTATE r1 C b1:" (i%2) " . . bank " k " " bank "status 0"
        for (j=0;j<2;j++) {
            stem=sprintf("%d %d execute_z%04d 1 i%d reg PSTATE r1 C b1:0 . .",k,j,k,k)
            print stem suffix > "plain"
            print stem (j?calls:"") suffix > "pairs"
        }
        print i,i+1,use,1,0,outcomes[code],helper > "verdicts"
        print i,i+1,4,0,1,outcomes[code] > "independent"
        print i,0 > "log"
        print i,0 > "traffic"
    }
    for (i=4180;i<6277;i++) print i,"0 0 0 0 FAILED outcome Failure(\"helper got wrong\")" > "verdicts"
    split("different R0|different _Z|terminal ok vs Error_ExceptionTaken|different _Z|different _PC|different FPSR",bad,"[|]")
    for (i=4180;i<4186;i++) {
        print i,"0 0 0 0 FAILED outcome Failure(\"" bad[i-4179] "\")" > "independent"
        print i,0 > "traffic"
    }
}'
sort -o helpers helpers
"$bin" select targets >keys.json
echo >>keys.json
test "$(hash keys.json)" = ed5fd18bf214f7f814bc4355d4a7ed3070f0f381418d492e172213cb828519d5
sed 's/zz0000/zz0001/' targets >bad
reject select bad
sed 's/,62,446,/,61,446,/' targets >bad
reject select bad
sed 's/,62,446,/,62,447,/' targets >bad
reject select bad
"$bin" suite keys.json plain pairs >stream
test "$(hash stream)" = 3603871aec2fb46e6c9d30597d1e58cc8f75b19ebb517773b05e70e0aaf113c0
for edit in '1s/bank/fake/' '4s/ end 1 / end 6 /' '4181s/status 0/status 1/' '8360d'; do
    sed "$edit" pairs >bad
    reject suite keys.json plain bad
done
printf '{"accessed":0,"written":0}' >memory.json
set -- answers keys.json helpers stream
"$bin" "$@" verdicts independent seeds memory.json log traffic >expected
test "$(hash expected)" = 93d83baf1499bb4809e2897a6b6c66f5efb49b2e5943ead75d7b73274e0f23a6
for edit in '1s/0 1 2/0 1 3/' '2s/Feature_1/other/' '4181s/ got / did /' '6277d'; do
    sed "$edit" verdicts >bad
    reject "$@" bad independent seeds memory.json log traffic
done
for edit in '1s/0 1 4/0 0 4/' '4181s/R0/R1/' '4186d'; do
    sed "$edit" independent >bad
    reject "$@" verdicts bad seeds memory.json log traffic
done
sed '1s/reg/changed/' seeds >bad
reject "$@" verdicts independent bad memory.json log traffic
reject "$@" verdicts independent seeds memory.json log log
mkdir data
cp plain data/direct.log
cp pairs data/paired.log
cp helpers data/helpers.txt
cp seeds data/seeds.txt
cp verdicts data/verdicts.txt
cp independent data/independent.txt
cp log data/c-memory.txt
cp traffic data/sail-memory.txt
printf cases >data/cases.bin
printf direct >direct.c
printf probes >probes.c
printf seed >seed.c
printf instrument >observer.c
printf 'bank\000' >bank
"$bin" report . >result
cmp result data/report.json
test "$(hash result)" = acff828537ea28469d316e4fe34c5d546aa5f905ea64775dd9bc09a41bc16756
rm data/events.txt data/inventory.json data/report.json
reject finish .

mkdir abi abi/data abi/variants
echo '{"run-arguments":true}' >abi/options.json
for stem in calls vector-length register lane matrix width; do
    printf 'fixture %s\n' "$stem" >"abi/variants/$stem.sail"
done
echo '{"signatures":2090,"samples":4180}' >abi/abi.json
echo '{"vector-length.sail":1,"register.sail":2,"lane.sail":3,"matrix.sail":4,"width.sail":5}' >abi/rejected.json
"$bin" report abi >summary
test "$(hash summary)" = bfed4767d54de3f41258deb03da9191e41928b94afb16ffb063cb8613b48d3a9
cmp summary abi/data/report.json
cmp abi/variants/calls.sail abi/data/calls.sail
rm abi/variants/width.sail abi/data/calls.sail abi/data/report.json
reject report abi

# The proof reader has its own live RAM and Lean fixtures. Here we check
# what its caller requires of measured totals and execution verdicts.
jq --arg memory "$(hash log)" '.memory=$memory' "$here/../ram_trials/proof.json" >plan
echo '{"rows":4180,"spans":9,"counts":{"accessed":513,"written":166,"R":3878,"W":4788}}' >stats
echo accepted >execution
set -- ram log execution stats plan
for edit in read-value write-value address wrong-op read-order write-order missing duplicate missing-row trailing; do
    echo rejected >>execution
    printf %s "$edit" >"change-$edit"
    set -- "$@" "change-$edit"
done
"$bin" "$@" >result
test "$(hash result)" = 46d14092c2f33ba94fa70dd15da63777b991b183dec2d25a27d62a057d1345c8
cp change-address change-missing
reject "$@"
printf missing >change-missing
echo rejected >>execution
reject "$@"
echo 'Matched 4,180 modeled trials, 2,097 changes, six independent controls and the 12 files.'
