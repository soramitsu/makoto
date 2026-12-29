#!/bin/sh
# Stable plans, source generation and rejection of malformed counterexamples.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/s1-render.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if test -n "${S1_RENDER_DRIVER:-}"; then
    driver=$S1_RENDER_DRIVER
else
    "$here/build.sh" "$tmp"
    driver=$tmp/target/debug/s1_render
fi
cd "$tmp"
templates="$here/templates"

digest() {
    if command -v sha256sum >/dev/null; then
        actual=$(sha256sum "$1")
    else
        actual=$(shasum -a 256 "$1")
    fi
    if [ "${actual%% *}" != "$2" ]; then
        echo "Changed S1 $1" >&2
        exit 1
    fi
}

reject() {
    if "$driver" "$@" >out 2>error; then
        echo "Expected S1 rejection for $*" >&2
        exit 1
    fi
    grep -q '^invalid S1 evidence or counterexample$' error
}

# Preserve the original 37 modules, 202 baseline names and 194 controls.
for family in Extended Tuple Mutable Control Projection Linear Dynamic SignedScale SignedSlice DualSlice; do
    "$driver" --plan "$here/fixtures/$family.json"
done > plan
digest plan 635789a0871810dea2c44b647450937c1527724c1756f24279f91ab8b1aca9b1
sed 's/"Pair"/"Bad.Name"/' "$here/fixtures/Tuple.json" > bad
reject --plan bad

echo '{"family":"SignedScale","action":"source","args":[10,-3,4,-7,8,30,40,-307,408]}' > request
"$driver" "$templates" request > source
digest source 1a0b474c8b13f55c3ea30644509058bc904377c18c707c2ab364410d0cb0fb75
sed 's/,-307//' request > bad
reject "$templates" bad

printf abc > core
printf b > before
printf x > after
"$driver" --edit core before after > changed
test "$(cat changed)" = axc
reject --edit changed before after
reject --first-of-two core before after
printf bbc > repeated
reject --edit repeated before after
"$driver" --first-of-two repeated before after > changed
test "$(cat changed)" = xbc

for term in tree inventory probe shape; do printf '%s' "$term" > "$term"; done
cat > sample <<'JSON'
{"family":"Multi","case":"Case","edit":"Edit","last":true,
 "observed":"goal","failed":"goal","row":2,"index":1,"binders":["v_p","x","w_q"],
 "ints":{"x":9},"lengths":[4,1],"flags":false}
JSON
"$driver" "$templates" sample core tree inventory probe shape > witness
grep -Fq '(3, 0x636261)' witness
grep -Fq '([0, 9, 0] : List Int)' witness
grep -Fq '([4, 0, 1] : List Nat)' witness
grep -Fq 'observed.rows[1]? = some probe' witness
for edit in 's/"x":9/"z":9/' 's/"row":2/"row":1/' 's/"failed":"goal"/"failed":"wrong"/' \
    's/\[4,1\]/[4]/' 's/"flags":false/"flags":0/'; do
    sed "$edit" sample > bad
    if cmp -s sample bad; then exit 1; fi
    reject "$templates" bad core tree inventory probe shape
done

echo '{"family":"Cross","case":"Case","edit":"Edit","row":1,"index":0,"failed":"g","observed":"g","binders":["x","y"],"ints":[0,1],"lengths":[0,1],"flags":[true,false],"options":[null,2]}' > cross
"$driver" "$templates" cross core tree inventory probe shape > witness
grep -Fq '[none, some 2]' witness
sed 's/\[null,2\]/[null]/' cross > bad
reject "$templates" bad core tree inventory probe shape
echo 'S1 plans, signed source, precise source edits and counterexample checks passed.'

# Check every refusal, including the first note identifying its caller.
cat > heap <<'JSON'
{"family":"Heap",
 "missing":[["","a","f"],["","b","g"],["","c","h"],["","d","i"],["","e","j"],["","f","k"]],
 "diagnostics":[["U0007","a",["f"]],["U0007","b",["g"]],["U0007","c",["h"]],
                ["U0007","d",["i"]],["U0007","e",["j"]],["U0007","f",["k","more"]]]}
JSON
"$driver" "$templates" heap
for edit in 's/U0007/U0008/' 's/"k","more"/"more","k"/' 's/"b",\["g"\]/"a",["g"]/'; do
    sed "$edit" heap > bad
    if cmp -s heap bad; then exit 1; fi
    reject "$templates" bad
done
echo '{"family":"SignedScale","action":"probe","args":[1,2,3,4,5,6,7,8,9],"row":7,"expected":"g","failed":"g","values":[10,-3,-7]}' > signed
"$driver" "$templates" signed core tree inventory probe > witness
grep -Fq 'probe model 10 (-3) (-7)' witness
sed 's/"expected":"g"/"expected":"stale"/' signed > bad
reject "$templates" bad core tree inventory probe
echo 'S1 heap diagnostic and signed cut checks passed.'

# Check both quotation grammars and sharing across repeated edits. The
# hashes came from the original independent control-flow and chain printers.
cat > flow <<'JSON'
{"mode":"inventory","data":{"rules":2,"goals":[{"id":"sample","class":"kind","binders":["x"],"carriers":["Int"],"hyps":[["lt",["var",0],["int","1"]]],"claim":["eq",["var",0],["int","0"]],"statement":"∀ (x : Int),\n  (h1 : x < (1 : Int)) →\n  x = (0 : Int)"}]},"signed":false,"projection":false}
JSON
"$driver" --terms flow > scalar
digest scalar df2ecfb68a42ab1f93f6c5614ea49f4e8b379e7e8717cf8bbd25be308af69b9c
jq -c '.projection=true' flow > projected
"$driver" --terms projected > terms
digest terms b119fa664e4d2c110c904354942d1b84d0142d5956eef564753b987c2e5b36a2
for edit in '.data.rules=1' '.data.goals+=.data.goals' '.data.goals[0].id+="\u200b"' \
            '.data.goals[0].binders=["0x"]' '.data.goals[0].claim[1]=["var",1]' \
            '.data.goals[0].claim[2]=["int","01"]' '.data.goals[0].claim[2][1]="-1"'; do
    for source in flow projected; do
        jq -c "$edit" "$source" > bad
        reject --terms bad
    done
done
for edit in '.data.goals[0].binders=["w0"]' '.data.goals[0].claim=["bool",true]' \
            '.data.goals[0].claim[1]=["bool",true]' '.data.goals[0].carriers=[["list","Int"]]'; do
    jq -c "$edit" projected > bad
    reject --terms bad
done
jq -c '.mode="chain" | .labels=[]' projected > chain
"$driver" --terms chain > initial
jq -jr '.declarations' initial > declarations
digest declarations 4eb95867f6e44cec569305b3cc5e4585b7cbb3161c7956d76dcbaa694db25147
jq -c --slurpfile data initial '.labels=$data[0].labels' chain > repeat
"$driver" --terms repeat > reused
jq -e '.rows=="[term7]" and .labels==[] and .declarations==""' reused > /dev/null
jq -c '.labels+=.labels' repeat > bad
reject --terms bad
jq -c '.data.goals[0].statement+=" "' chain > bad
reject --terms bad
echo 'S1 scalar, projection and shared statement checks passed.'
# Compare a complete module with the earlier chain generator. Keep a
# separate probe for each failed goal and share declarations across edits.
echo '{}' > chain-templates
for tmpl in "$templates"/chain/*.lean.in "$templates"/OptionByte.lean.in; do
    file=$(basename "$tmpl")
    jq -c --arg k "$(printf '%s' "$file" | cut -d. -f1)" --rawfile src "$tmpl" \
        '.[$k]=$src' chain-templates > next
    mv next chain-templates
done
jq -c --slurpfile t chain-templates '
    .data | .goals += [.goals[0] + {id:"other"}] |
    {templates:$t[0],family:"Chain",case:"Example",roots:{p:3},sizes:[{x:2}],
     controls:true,byte:17,byte_roots:["p"],guarded:[],decoded:"",
     arrays:[["Example","Wrong",{x:[1,2]}]],observations:[
        {shape:"valid",raw:"{}",tree:".obj []",
         info:(. + {core:"sha256:baca26f089e3e2e4f24b550835c8062c7db9cad9aa6d2be7251408267b99c6b4"})},
        {edit:"Wrong",failed:["sample","other"],sample:[[{x:-1},{x:2}],{x:2},[],true],
         shape:"changed",raw:"[]",tree:".arr []",
         info:(. + {core:"sha256:6781b45f2de05826c4298081a4fe21d9d8b12dace64ff19dba088ddc61c4591c"})}]}' \
    chain > module
"$driver" --chain module > generated
digest generated 686401d942b3c7de942ad04ac738f0cb0d282db20ce5b1e3a01056382c25625d
for edit in '.byte_roots=["missing"]' '.arrays[0][2].x=[0,256]' '.arrays[0][2].x=[1]' \
            '.observations[1].sample[0][0].unknown=0' '.observations[1].sample[1].unknown=1' \
            '.observations[1].sample[2]=["unknown"]' '.observations[1].sample[3]=["unknown"]' \
            '.observations[1].failed=[]' '.observations[1].failed[1]="missing"' \
            '.observations[1].sample[0]|=.[0:1]' '.observations[0].raw+=" "' \
            '.observations[0].info.goals[0].statement+=" "' '.templates.Valid+="@9@"'; do
    jq -c "$edit" module > bad
    reject --chain bad
    test ! -s out
done
echo 'S1 shared evidence and counterexample checks passed.'

# The independent addition renderer emitted this complete positive
# module. Only this fixture uses statement strings as Lean propositions.
echo '{}' > arithmetic-templates
for key in Header Evidence Valid Typed; do
    jq -c --arg k "$key" --rawfile src "$templates/arithmetic/$key.lean.in" \
        '.[$k]=$src' arithmetic-templates > next
    mv next arithmetic-templates
done
jq -nc --slurpfile t arithmetic-templates '
    {mode:"addition",templates:$t[0],cases:[{raw:"{}",tree:".obj []",
       info:{rules:2,core:"sha256:baca26f089e3e2e4f24b550835c8062c7db9cad9aa6d2be7251408267b99c6b4",
       goals:[range(8)|{id:("g"+tostring),class:"example",binders:[],hyps:[],
              claim:["eq",["int","1"],["int","1"]],statement:"1 = 1"}]}}]}' > addition
"$driver" --arithmetic addition > result
digest result f6334110cbe69df387c734e6896fe46b1325319fafecf80976d8f54547420160
for edit in '.cases[0].info.goals[0].claim[1]=["var",3]' \
            '.cases[0].info.goals[1].claim[1]=["int","01"]' \
            '.cases[0].info.goals[2].statement="1 = 1; sorry"' \
            '.cases[0].info.goals[3].class="a\u0000"' \
            '.cases[0].info.goals[4].statement="h6"' '.cases[0].raw="[]"' \
            '.cases[0].info.goals|=.[0:7]' '.cases[0].info.rules=1' '.cases+=.cases'; do
    jq -c "$edit" addition > bad
    reject --arithmetic bad
    test ! -s out
done
jq -nc '{mode:"extra",raw:({fns:[1,2,3,4,5,{ensures:[{prop:{kind:{Binary:["Eq"]}}}]},7]}|tojson)}' > edit
"$driver" --arithmetic edit > mutated
jq -e '.fns|length==8 and .[5]==.[7]' mutated > /dev/null
jq -c '.mode="altered"' edit > change
"$driver" --arithmetic change > mutated
jq -e '.fns[5].ensures[0].prop.kind.Binary[0]=="Le"' mutated > /dev/null
sed 's/Eq/Le/' change > bad
reject --arithmetic bad
echo 'S1 arithmetic vocabulary, ordered goals and schema controls passed.'

# The independent CoreVC drivers selected 292 ordered conclusions across
# the five fixtures, including all three sample counterexamples.
: > empty
: > names
fixtures=$here/fixtures/corevc.json
for family in sample widths calls rec loop; do
    jq -c --arg f "$family" '{family:$f,fixture:.[$f],mode:"plan",controls:true}' "$fixtures" > request
    "$driver" --core request empty empty > plan
    jq -r '.conclusions[]' plan >> names
    jq -c '.fixture.targets+=.fixture.targets[0:1]' request > bad
    reject --core bad empty empty
done
digest names 18310558fabdf4014e9f95c0dfd3ffb78502e856fbf6216ef454057d220c8daf
jq -c '.mode="edit" | .name="Stall"' request > control
"$driver" --core control "$here/../core_vc_loop/main.mkt" empty > stalled
grep -Fq 'left - 0;' stalled
grep -Fq 'total + 0;' stalled
reject --core control stalled empty
cat "$here/../core_vc_loop/main.mkt" "$here/../core_vc_loop/main.mkt" > twice
reject --core control twice empty
jq -c --slurpfile src flow '.mode="statements" | .info=$src[0].data | .info.goals = [range(6) | $src[0].data.goals[0]]' request > bad
reject --core bad empty empty
echo 'S1 CoreVC plans and source controls passed.'

# Check both wire paths using a small proof fragment. Changing the source
# must fail before any part of the split proof is emitted.
cat > raw-proof <<'LEAN'
namespace Makoto.S1.CoreVC.Native.Example.Goal3
theorem decoded : EvidenceRead.read receipt.bytes = some (direct e ws) :=
  EvidenceRoundtrip.read_canonical _ _ rfl rfl (by decide +kernel)
theorem accepted := by
  rw [replay_rows routed regenerated]
  unfold MixedReceipt.replayPrepared accept
  rw [routed]
  decide +kernel
theorem wrongId := by
  unfold MixedReceipt.replayPrepared accept
  rw [routed]
  decide +kernel
end Makoto.S1.CoreVC.Native.Example.Goal3
LEAN
jq -nc --rawfile header "$templates/direct/Goal.lean.in" --rawfile indexed "$templates/direct/Indexed.lean.in" \
    '{mode:"split",templates:{Goal:$header,Indexed:$indexed},row:3,branches:[[[1,0]]],weights:[[1]],joins:false}' > short
"$driver" --direct short raw-proof > small
jq -ej '.[0]+.[1]' small > proof
digest proof 29528b69aae80a024316e4728b0e794a99f033529727b1a75f92f129d9255e18
jq -c '.branches=[ [range(129) | [1,0]], [[0,1]] ] | .weights=[[1],[1]]' short > large
"$driver" --direct large raw-proof > big
jq -ej '.[0]+.[1]' big > proof
digest proof 48cf4f0818cc96f4dbba66ba174c852095e4a8185c8e7a2d0f0617064d76f3c3
sed 's/by decide +kernel/by decide/' raw-proof > bad
reject --direct short bad
sed 's/Goal3/Goal4/g' raw-proof > bad
reject --direct short bad
cat raw-proof raw-proof > bad
reject --direct short bad
# Two columns fit 46 nonzero rows in 4096 steps. Row 47 crosses that limit.
jq -c '.mode="limits" | .weights=[[range(46) | 1] + [0]]' short > budget
test "$("$driver" --direct budget empty)" = '[256,4096]'
jq -c '.weights[0][46]=1' budget > boundary
test "$("$driver" --direct boundary empty)" = '[256,8192]'
jq -c '.mode="limits" | .weights=[[range(110) | 1]]' short > budget
test "$("$driver" --direct budget empty)" = '[256,8192]'
jq -c '.mode="limits"' large > budget
test "$("$driver" --direct budget empty)" = '[1024,4096]'
jq -nc --rawfile t "$templates/direct/Distance.lean.in" '{mode:"distance",templates:{Distance:$t}}' > request
"$driver" --direct request "$here/../CoreVCCallExample.lean" > distance
digest distance 0c02fe66e42e2c8f7c2ebcb700f7d81802eb9f8d182ecdd4c91fe27e46df741d
reject --direct request empty
echo 'S1 direct ledger, branch budgets and split controls passed.'

# Select exactly one copy of AxiomCheck under the qualified module name.
jq -nc --slurpfile model "$here/fixtures/Modules.json" --slurpfile reserve "$here/fixtures/Reservation.json" \
  '{model:$model[0],reservation:$reserve[0],support:["Makoto.Prelude","Makoto.V2","CoreJson","CoreBytes","AxiomCheck"]}' > reserve
"$driver" --reserve-plan reserve > layout
digest layout 3c9b6e29fa3975bc4e7d121d88dbf48528d4db34b1ab16c10c873700acbfd6c3
jq -c '.support+=["AxiomCheck"]' reserve > bad
reject --reserve-plan bad
jq -c 'del(.reservation.owner_names)' reserve > bad
reject --reserve-plan bad
cat > calls <<'LEAN'
private theorem checked : [observed program 5, observed program 6, observed program 7]
end Makoto.S1.Heap.Contracts.Open
LEAN
"$driver" --reserve-site calls "$here/../ReserveSite.lean.inc" > linked
cat calls "$here/../ReserveSite.lean.inc" > combined
cmp linked combined
sed 's/observed q 6/observed q 7/' "$here/../ReserveSite.lean.inc" > bad
reject --reserve-site calls bad
reject --reserve-site linked "$here/../ReserveSite.lean.inc"
echo 'S1 reserve plan and storage site checks passed.'

# Reproduce the three checked worker edits and preserve the ordered
# theorem list without relying on the Python host.
jq -nc --slurpfile fixture "$here/fixtures/Worker.json" '{mode:"plan",fixture:$fixture[0]}' > worker
"$driver" --worker worker empty empty empty > schedule
jq -r '.support[],.modules[],.targets[]' schedule > names
digest names eaf104cf91993cd7cae3b9a514cad5c5d31e091f9cf6ef8d8455de5df2f01b5f
jq -c '.fixture.targets+=.fixture.targets[0:1]' worker > bad
reject --worker bad empty empty empty
for i in 1 2 3; do
    jq -c --argjson i "$i" '.mode="edit" | .index=$i' worker > request
    "$driver" --worker request "$here/../task/main.mkt" empty empty > "worker-$i"
    reject --worker request "worker-$i" empty empty
done
digest worker-1 4439c9ec06d7636720fa4cf4ba8a9ef0aaa6289f9f3e1705d9827271c33ba105
digest worker-2 098b4bb76937c6f014cb16be1f80fc518978fc86e1efcf755c2904137e69d1ce
digest worker-3 22e88c30ea6e1340c245777f0f8eec0893d2dff9d8b47632322acd9202ef4b28
echo 'S1 task ownership plan and worker source controls passed.'
