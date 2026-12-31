#!/bin/sh
set -eu

here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
temp=$(mktemp -d)
trap 'rm -rf "$temp"' EXIT
if [ "$#" = 0 ]; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$temp/"
    "${KAMOTSU:-kamotsu}" --package "$temp" build >&2
    bin=$temp/target/debug/guard_inventory
else
    bin=$1
fi

digest() {
    shasum -a 256 | cut -d ' ' -f 1
}

reject() {
    if "$bin" "$@" > "$temp/rejected" 2> "$temp/errors"; then
        echo 'Unexpected acceptance' >&2
        exit 1
    fi
    test ! -s "$temp/rejected"
}

# An internal B, a BL to the next routine, a tail branch back to the
# first entry and a call to a Darwin import, in that order.
cat >"$temp/functions" <<'JSON'
{"functions":[[4096,0,8],[4104,8,4],[4108,12,4]],"symbols":[[4096,"_f"],[4104,"_one"],[4108,"_two"]],
 "entries":[[0,4096]],"imports":[[4116,"_bzero"]],"probes":[4100]}
JSON

# Recover the names from the image's raw symbol bytes. A repeated spelling,
# even in a different section, cannot identify a unique text symbol.
printf %s _f_one_two_x >"$temp/string-table"
jq '{text:3,functions,symbols:[[0,2,4096,3],[2,6,4104,3],[6,10,4108,3],
    [10,12,4108,3],[10,12,4120,4]]}' "$temp/functions" >"$temp/image-index"
jq '.entries' "$temp/functions" >"$temp/entries"
jq '{imports,probes}' "$temp/functions" >"$temp/links"
"$bin" metadata "$temp/image-index" "$temp/string-table" "$temp/entries" "$temp/links" >"$temp/metadata"
jq -e -s '.[0]==.[1]' "$temp/functions" "$temp/metadata" >/dev/null
jq '.symbols[0][1]=13' "$temp/image-index" >"$temp/change"
reject metadata "$temp/change" "$temp/string-table" "$temp/entries" "$temp/links"

echo '{"fns":[{"name":{"module":"test","name":"f"}}]}' >"$temp/program"
printf '\001\000\000\024\001\000\000\224\376\377\377\027\002\000\000\224' >"$temp/branches"
"$bin" transfers "$temp/functions" "$temp/program" "$temp/branches" >"$temp/graph"
jq -e '.[0]==[[4096,"test::f"],[4104,"_one"],[4108,"_two"]] and
       (.[1]|map([.pc,.target,.transfer,.callee]))==[[4100,4104,"BL","_one"],[4104,4096,"B","test::f"]] and
       .[2]==[{caller:"_two",callee:"_bzero",pc:4108,target:4116,transfer:"BL",evidence:[]}] and
       .[3]==[4100]' "$temp/graph" >/dev/null
for change in '.entries[0][0]=1' '.entries[0][1]=4100' '.symbols+=.symbols' '.imports=[]' \
              '.functions[1][0]=4100' '.functions[2][1]+=4' '.probes+=.probes'; do
    jq "$change" "$temp/functions" >"$temp/change"
    reject transfers "$temp/change" "$temp/program" "$temp/branches"
done
reject transfers "$temp/functions" "$temp/program" "$temp/branches" extra

# Feed the decoded branch addresses to different checker families. Include
# a second proof for one edge and an unreachable path for the return edge.
jq --arg image "$(digest <"$temp/branches")" --arg core "$(jq -cSj . "$temp/program"|digest)" '
    {readers:{sites:[]},fixtures:{sites:[]},frame_fixtures:{sites:[]},sha:{sites:[]},
     sha_final:{sites:[]},forward:{sites:[.[1][0]],canonical_json_sha256:$core},
     frame:{sites:[.[1][0]],memory_imports:[]},literal:{sites:[],memory_imports:[]},
     text:{internal_sites:[.[1][1]+{status:"unreachable here"}],memory_sites:[],domain:{limit:2}},
     text_fixtures:{sites:[],memory_sites:[]},memory:{sites:[.[2][0]|.address=.pc|del(.pc)]},
     guards:{sites:[],failure_calls:0},crc:{sites:[]},sha_loops:{sites:[]},
     probes:{sites:[{pc:4100,caller_start:4096,target:"___chkstk_darwin"}],seed_abi:null},
     bounds:{local:{core_entries:1},transitive:{core_entries:1}}}|map_values(.image_sha256=$image)' \
    "$temp/graph" >"$temp/claims"
set -- "$temp/functions" "$temp/program" "$temp/branches"
"$bin" compose "$@" "$temp/claims" >"$temp/composition"
jq -e '
    (.[0][0].evidence|map(.checker_record))==[["forward","sites",0],["frame","sites",0]] and
    .[1].indirect_stack_probes[0].caller=="test::f" and
    .[2].internal_transfer_outcomes=={"domain proved":1,"unreachable on admitted domain":1} and
    .[2].direct_import_transfers==1 and .[2].darwin_imports==["_bzero"] and
    .[2].proof_domains.text=={domain:{limit:2}} and .[2].proof_domains.probes=={seed_abi:null} and
    .[2].whole_package_functional_refinement==false' "$temp/composition" >/dev/null
test "$(jq -aS '.[0]' "$temp/composition"|digest)" = "$(jq -r '.[2].call_inventory_sha256' "$temp/composition")"
test "$(jq -aS '.[1]' "$temp/composition"|digest)" = "$(jq -r '.[2].import_inventory_sha256' "$temp/composition")"
for change in '.memory.sites=[]' '.forward.sites[0].outcome="unreachable"' '.text.internal_sites=[]' \
              '.frame.sites[0].caller="other"' '.forward.sites[0].callee="wrong"' '.memory.sites[0].target=0' \
              '.probes.sites=[]' '.probes.sites[0].caller_start=4100' '.bounds.image_sha256="other"' \
              '.forward.canonical_json_sha256="changed"' '.guards.sorted_core_json_sha256="changed"'; do
    jq "$change" "$temp/claims" >"$temp/change"
    reject compose "$@" "$temp/change"
done


# Exercise the archive layer separately from the signed source readers.
# The fixture supplies the already-checked source binding for this layer.
mkdir "$temp/work" "$temp/out"
jq -n --arg sha "$(digest <"$temp/program")" \
    '{source:({file:"program",sha256:$sha}|{core:.,ofuda:.,replay:.})}' >"$temp/refs"
jq -r 'keys[]' "$temp/claims" >"$temp/roles"
while read -r role; do
    jq --arg role "$role" '.[$role]' "$temp/claims" >"$temp/$role.json"
    jq -n --arg role "$role" --arg sha "$(digest <"$temp/$role.json")" \
        '{($role):{file:($role+".json"),sha256:$sha}}' >>"$temp/refs"
done <"$temp/roles"
jq -s add "$temp/refs" >"$temp/manifest"
jq 'del(.sha)' "$temp/manifest" >"$temp/change"
reject stage "$temp/change" "$temp" "$temp/work"
"$bin" stage "$temp/manifest" "$temp" "$temp/work" >"$temp/verified"
cmp "$temp/work/artifact" "$temp/program"
cmp "$temp/work/ofuda" "$temp/program"
cmp "$temp/work/replay" "$temp/program"
jq '.guards.sha256="stale"' "$temp/verified" >"$temp/change"
reject domains "$temp/change" "$temp" "$temp/program" "$temp/work"
"$bin" domains "$temp/verified" "$temp" "$temp/program" "$temp/work" >"$temp/reports"
jq -e -s '.[0]==.[1]' "$temp/claims" "$temp/reports" >/dev/null

echo '{"fixture":true}' >"$temp/binding"
: >"$temp/empty"
set -- "$temp/binding" "$temp/empty" "$temp/program" "$temp/manifest" "$temp/manifest" "$temp/out" "$temp/out"
for change in '.[0][0].pc+=4' '.[1].indirect_stack_probes=[]' '.[2].call_inventory_sha256="stale"'; do
    jq "$change" "$temp/composition" >"$temp/change"
    reject publish "$temp/change" "$@"
done
test ! -e "$temp/out/composition.json"
"$bin" publish "$temp/composition" "$@" >"$temp/published"
jq -e -s '.[0]==.[1] and .[0].source_binding.fixture and .[0].check_manifest=="../manifest"' \
    "$temp/out/composition.json" "$temp/published" >/dev/null
test "$(digest <"$temp/out/calls.json")" = "$(jq -r .call_inventory_sha256 "$temp/published")"
test "$(digest <"$temp/out/imports.json")" = "$(jq -r .import_inventory_sha256 "$temp/published")"
test "$(digest <"$temp/manifest")" = "$(jq -r .check_manifest_sha256 "$temp/published")"

# The fresh release uses the same checked site inventory and adds the
# source verifier result, linked build and exact rule snapshot.
jq 'map_values(.file // {})' "$temp/manifest" >"$temp/mapping"
"$bin" regenerated "$temp/mapping" "$temp" >"$temp/regenerated"
jq -es '.[0]==.[1]' "$temp/regenerated" "$temp/claims" >/dev/null
jq '.guards="../guards.json"' "$temp/mapping" >"$temp/change"
reject regenerated "$temp/change" "$temp"
jq 'del(.frame)' "$temp/mapping" >"$temp/change"
reject regenerated "$temp/change" "$temp"
mkdir -p "$temp/new/build"
echo '{"summary":{"goals":3}}' >"$temp/cert"
echo '{"source":"digest"}' >"$temp/rules"
jq '.[2] | {image_sha256}' "$temp/composition" >"$temp/build"
echo '{"image_sha256":"changed"}' >"$temp/wrong"
set -- "$temp/cert" "$temp/rules" proofs-X "$temp/new"
reject fresh "$temp/composition" "$temp/binding" "$temp/wrong" "$@"
reject fresh "$temp/composition" "$temp/binding" "$temp/build" "$temp/cert" "$temp/rules" 'proofs-/bad' "$temp/new"
test ! -e "$temp/new/composition.json"
"$bin" fresh "$temp/composition" "$temp/binding" "$temp/build" "$@" >"$temp/full"
cmp "$temp/new/calls.json" "$temp/out/calls.json"
cmp "$temp/new/imports.json" "$temp/out/imports.json"
jq -es '.[0]==.[1] and .[0].source_obligations.goals==3 and
    .[0].proof_directory=="proofs-X" and .[0].build.lowering=="release"' \
    "$temp/new/composition.json" "$temp/full" >/dev/null
test "$(printf '%s' '{"source": "digest"}' | digest)" = "$(jq -r .rules_sha256 "$temp/full")"


# The independent inventory generator emitted these Lean declarations
# for sha2::new on the linked Norito release image.
xxd -r -p > "$temp/arm" <<'HEX'
ff0302d1fd7b07a9fdc3019189000090297d42f9290140f9a9831ff800e4006fe00301ade00302ad490000f029012c91200540ade00700ad000500ade00741ad000501ade00742ad000502ad1f3100f9a8835ff889000090297d42f9290140f93f0108eb81000054fd7b47a9ff030291c0035fd6782c0094
HEX
"$bin" scan "$here/scan.json" "$temp/arm" > "$temp/scanned"
test "$(jq -jr .inventory "$temp/scanned" | digest)" = 2c553d6b20f9df639eb82e8e9ed0d1255b6b78e3eb3889b723421421e6d50a1e
test "$(jq -jr .theorem "$temp/scanned" | digest)" = 0e5c27f825797c1f9150f46846073f4da5d1e9e20447bc302673a7556b83be12
jq '.functions[0][1] -= 1' "$here/scan.json" > "$temp/change"
reject scan "$temp/change" "$temp/arm"
jq '.rows[0].site.failure += 4' "$here/scan.json" > "$temp/change"
reject scan "$temp/change" "$temp/arm"

# Reuse the eight guarded observations, one per family. A stream proof
# contributes its own regenerated indexed-store declaration.
jq '{frame:"Frame",units:"UnitFixture",sha_fixtures:"ShaFixture",init:"Initial",
     final:"Finalizer",digest:"Digest",text:"TextEntry",update:"Update"} as $names |
    {rows,groups:[.groups[] | [.[0], $names[.[0]], 1,
         (.[1].entries // [.[1].updates[] | .declarations="indexedGuard"])]]}' \
    "$here/../guard_goals/body-observations.json" > "$temp/claims"
"$bin" claims "$temp/claims" > "$temp/summary"
test "$(jq -jr .theorems "$temp/summary" | digest)" = 6733e4a8f7c4d15a813c83556f8c4ebcc429af38aadd04c9925b7fbad32124ef
for change in '.groups[0][3][0].slot=-104' '.groups[2][3]=[]' '.groups[4][3][0].cases[0].tag=3' \
              '.groups[5][3][0].cases |= .[1:]' '.groups[7][3][0].declarations="x\nx"'; do
    jq "$change" "$temp/claims" > "$temp/change"
    reject claims "$temp/change"
done

"$bin" loans "$here/loans.json" > "$temp/loans"
test "$(jq -jr .source "$temp/loans" | digest)" = 04b1a271acc4036aa9b2b06ab76b6aefc98087e540bdfa4cf6583a299bccad0c
for change in '.[0].expected=2' '.[-1].sites=[]' '.[0].windows[0][0]="bad label"' '.[1]=.[0]'; do
    jq "$change" "$here/loans.json" > "$temp/change"
    reject loans "$temp/change"
done

# Regenerate the live-PC predicate, word block and whole-image theorem
# for the same linked routine. Use the complete import table shape.
jq '{start:1536, entries:[1536], imports:[47188,47200,47212,47224],
    probes:[], slot:66808, terminal:47188, sites:[.rows[0].site],
    normal:[{check:1616, next_pc:1640, theorems:["checkedNormal6_0"],
             sha256:"normal", source_sha256:"normal"}]}' "$here/scan.json" > "$temp/flow"
set -- "$here/FailureModel.lean.inc" "$here/FailureGate.lean.inc" \
       "$here/FailurePart.lean.inc" "$here/FailureExcluded.lean.inc"
"$bin" flow "$temp/flow" "$temp/arm" "$@" > "$temp/image"
test "$(jq -jr '.[0]' "$temp/image" | digest)" = f98acb389ab3a61d12c5e97a1e69d3260a9cc35cbe315db17895f5bd64ee5c58
test "$(jq -jr '.[1][0][1]' "$temp/image" | digest)" = 333483264d5ba05f3ab79fe364e4ac3aebc29e9d5630aedf54b03b992bd21a66
test "$(jq -jr '.[2]' "$temp/image" | digest)" = 918782e0e3b0dc0bab5aaebf912bd37f9732c7deda8f4b48550cf8be1a537aea
for change in '.entries+=[1620]' '.entries+=[1652]' '.sites[0].failure-=4' '.terminal+=12' \
              '.normal=[]' '.normal[0].theorems=[]' '.normal[0].next_pc+=4' '.normal[0].sha256="altered"'; do
    jq "$change" "$temp/flow" > "$temp/change"
    reject flow "$temp/change" "$temp/arm" "$@"
done
head -c 119 "$temp/arm" > "$temp/short"
reject flow "$temp/flow" "$temp/short" "$@"

# Join the six independently generated reports from a second release.
# The fixture retains the actual sha2::new instruction and proof hashes.
set -- "$here/GuardFailureCalls.lean.inc" "$here/GuardFailure.json.in"
"$bin" protected "$here/protected.json" "$@" > "$temp/packet"
test "$(jq -jr '.[0]' "$temp/packet" | digest)" = 1d3fb3f55d2e668326e1aa2f3edaea3036f21ee61891c96e89edc88f223ce9a6
test "$(jq -cjrS '.[1]' "$temp/packet" | digest)" = d4536517b8b5177a9641d51c27bd0c49996103a134c6c65d7fff5fd4b89209bd
for change in '.reports.typed.entries={}' '.reports.typed.linked_guard_proof_sha256="altered"' \
              '.reports.body.entries[0].failure+=4' '.reports.normal.entries[0].guard+=8' \
              '.reports.reload.entries[0].reload+=12' '.reports.flow.entries+=1' \
              '.reports.linked.guard_words-=1' '.modules.normal[0].typed="altered"' \
              '.sites[0].failure_word+=1' '.failures[0].transfer="B"' '.failures=[]'; do
    jq "$change" "$here/protected.json" > "$temp/change"
    reject protected "$temp/change" "$@"
done
echo "Release guard inventory, saved return slots and failure proofs passed"
