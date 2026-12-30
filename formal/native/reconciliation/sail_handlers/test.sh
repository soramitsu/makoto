#!/bin/sh
# Synthetic programs keep the reader tests independent of the Arm archive.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    bin=$work/target/debug/sail_handlers
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$work"
reject() {
    rc=0
    "$bin" "$@" >output 2>errors || rc=$?
    test "$rc" = 1 && test ! -s output || exit 1
}

"$bin" options --bundle /a --new '/b b' --model=/c --out /d --old >args
jq -e '.old and .new == "/b b" and .model == "/c"' args >/dev/null
reject options --bundle /a --model=/c --out /d
reject options --bundle /a --new /b --model=/c --out /d --out /e

printf 'reserved\n' >reserved
jq -cn --rawfile source reserved '[
    [{"Reserved":[[1017,4294901760,0,[[0,16]]]]},{},[]],
    {"Reserved":[[1017,4294901760,0,[[48,0]]]]},{"SailReserved":$source}]' >projection
jq -nr '"def sites : List (Nat × Nat) := ["+
    ([range(971)|"(0x\(.), 0xdeadbeef)"] | join(",\n"))+"]"' >registers
"$bin" sites projection reserved registers >trace
jq -e 'length == 971 and .[970] == [2416,3735928559]' trace >/dev/null
for edit in '.[1].Reserved[0][3][0][0] = 64' '.[1].Reserved[0][3][0][1] = 1' \
            '.[0][0].Reserved[0][1] = 0' '.[2].SailReserved += "x"'; do
    jq "$edit" projection >bad
    reject sites bad reserved registers
done
sed '1d' registers >bad
reject sites projection reserved bad

# The groups are independent of the proof sources. Even whitespace in
# one regenerated Lean source must break the comparison.
printf '%s\n' '{"Sample":"theorem sample : 0 ≤ 1 := by decide\n"}' >proofs
jq -c '. as $p | ["dispatch","decode","execution","memory","branch","offsets","parts"] |
    map({key:.,value:$p}) | from_entries' proofs >groups
"$bin" exports proofs groups >hashes
expected=$(printf '%s\n' '{"Sample":"theorem sample : 0 \u2264 1 := by decide\n"}' | shasum -a 256 | cut -d' ' -f1)
jq -e --arg hash "$expected" 'length == 7 and ([.[]]|unique == [$hash])' hashes >/dev/null
for group in dispatch decode execution memory branch offsets parts; do
    jq --arg k "$group" '.[$k].Sample += " "' groups >bad
    reject exports proofs bad
done
echo '{}' >empty
reject exports empty groups

prior=d65d3d2747bfc627b2b20051b6383aa250cdf836fc1eda3b45113348c001fefa
later=ab457ba8338739e152a52cc057c2b1f256776736fba93196a8bc6d40ac839748
ref=$(shasum -a 256 reserved | cut -d' ' -f1)
jq -cn --arg prev "$prior" --arg next "$later" --arg ref "$ref" --slurpfile hashes hashes '
    def slots($x;$a;$b): [range($a;$b) | [., "a\($x)_\(.)", "b\($x)_\(.)"]];
    def bindings($n): [range($n)|{key:tostring,value:["symbol\(.)","s\(.)","c\(.)","r\(.)"]}] | from_entries;
    {decoder:bindings(62), execution:bindings(35)} as $bindings |
    def observed($i):
        {definitions:($bindings|map_values(map_values([.[1],.[$i]]))),
         groups:{Reserved:1,DataProcImm:23,BranchExcSys:69,LoadStore:295,DataProcReg:73,DataProcFPSIMD:575},
         requests:[range(971)]};
    def report($x;$i):
        {model:$x, sail:"source", reserved_sha256:$ref, branch_paths:{paths:196},
         scratch:{model_sha256:$x,static_cells:{lbits:489,sail_int:1194}},
         predicates:288,transfers:2560,z3:"test",clauses:1036,observations:observed($i),
         dispatch:{Reserved:slots($i;1;2),DataProcImm:slots($i;2;25),BranchExcSys:slots($i;25;94),
                   LoadStore:slots($i;94;389),DataProcReg:slots($i;389;462),DataProcFPSIMD:slots($i;462;1037)},
         exports:$hashes[0]};
    def probe($model;$different;$initial;$kind;$mask):
        {model:$model,requests:[[1]],observed:{cases:1308,taken:633,reset:true,different:$different,
                                              initial:$initial,prefix_kind:$kind,prefix_mask:$mask}};
    [observed(2),$bindings,report($prev;2),report($next;3),
        probe($prev;633;0;0;268435519),probe($next;0;9;5;0)]' >paired
"$bin" archive paired reserved >verdict
test "$(cat verdict)" = ok
for change in '.[3].dispatch.DataProcImm |= reverse' '.[3].observations.requests[0] = 7' \
        '.[2].dispatch.Reserved[0][2] = .[2].dispatch.Reserved[0][1]' \
        '.[2].dispatch.Reserved[0][0] = 1036' '.[3].exports.branch = "changed"' \
        '.[3].scratch.static_cells.sail_int += 1' '.[4].observed.prefix_mask = 1' \
        '.[5].requests = []' '.[1].execution["0"][1] = "changed"' \
        '.[1].decoder["1"][3] = "changed"' '.[3].transfers -= 1' '.[2].model = .[3].model'; do
    jq "$change" paired >bad
    reject archive bad reserved
done
jq '.[0]' paired >baseline
jq '.[3] | del(.model,.sail,.reserved_sha256,.clauses)' paired >observed
"$bin" report baseline observed reserved projection registers >summary
model=$(shasum -a 256 projection | cut -d' ' -f1)
sail=$(shasum -a 256 registers | cut -d' ' -f1)
jq -cS --arg model "$model" --arg sail "$sail" '.[3] | .model=$model | .sail=$sail' paired >expected
cmp expected summary
for change in '.observations.requests[0] = 1' '.observations.extra = true' \
        'del(.observations.definitions.decoder["0"])' 'del(.dispatch.Reserved)'; do
    jq "$change" observed >bad
    reject report baseline bad reserved projection registers
done
echo 'Checked 971 sites, seven export groups, both handler reports and the paired probes.'
