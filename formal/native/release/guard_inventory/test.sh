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
