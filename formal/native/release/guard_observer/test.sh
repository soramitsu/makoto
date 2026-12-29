#!/bin/sh
# Compare the independent observer to one archived ABI entry and to the
# separate guard_goals decoder. No Lean or release archive is required.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/guard-observer.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
case "$#" in
    0)
        for name in guard_observer guard_goals; do
            mkdir "$tmp/$name"
            cp -R "$here/../$name/Kamotsu.toml" "$here/../$name/src" "$tmp/$name/"
            "${KAMOTSU:-kamotsu}" --package "$tmp/$name" build >&2
        done
        observer=$tmp/guard_observer/target/debug/guard_observer
        generator=$tmp/guard_goals/target/debug/guard_goals ;;
    2)
        observer=$(CDPATH='' cd -- "$(dirname "$1")" && pwd -P)/$(basename "$1")
        generator=$(CDPATH='' cd -- "$(dirname "$2")" && pwd -P)/$(basename "$2") ;;
    *) exit 2 ;;
esac
cd "$tmp"
refuse() {
    if "$observer" "$@" >partial 2>err || [ -s partial ]; then
        echo "unexpected acceptance or partial result for $*" >&2
        exit 1
    fi
    grep -q 'invalid linked guard evidence' err
}
xxd -r -p "$here/code.hex" >code
xxd -r -p "$here/depths.hex" >depths
"$observer" one "$here/entry.json" code >site
jq -e -s '.[0]==.[1]' "$here/site.json" site >/dev/null
jq -c '{start,terminal,slot,rows:[{start,symbol,size:120}],imports:[.terminal],probes:[]}' "$here/entry.json" >input
pkg=$here/../guard_goals
"$generator" canaries input code depths "$pkg/GuardSequence.lean.inc" "$pkg/GuardSite.json.in" \
    "$pkg/GuardMutations.lean.inc" >generated
jq -cs '.[0]+{sites:[.[1]]}' input site >observed
"$observer" sites >report
jq -e '.instructions==30 and .failure_calls==1' report >/dev/null
for edit in '.slot+=8' '.depths=[]' '.depths[2]=0'; do
    jq "$edit" "$here/entry.json" >changed
    refuse one changed code
done
jq '.terminal+=4' "$here/entry.json" >changed
"$observer" one changed code >absent
[ "$(cat absent)" = null ]
head -c119 code >short
refuse one "$here/entry.json" short
cp observed original
for edit in '.sites[0].frameDepth+=8' '.sites=[]' '.rows=[]'; do
    jq "$edit" original >observed
    refuse sites
done
echo '[]' >names
"$observer" expected names >base
jq -e 'length==31 and length==(unique|length)' base >/dev/null
echo '["sha512::update_prefix","frame::inspect_header_bounded"]' >names
"$observer" expected names >extended
jq -e 'length==33 and length==(unique|length)' extended >/dev/null
mkdir out
echo module >out/ProtectedNoFailure.lean
sha=$(shasum -a 256 out/ProtectedNoFailure.lean | cut -d' ' -f1)
echo '{"report":{"proof_sha256":"'"$sha"'"}}' >generated
"$observer" linked-result >accepted
echo changed >>out/ProtectedNoFailure.lean
refuse linked-result
echo '["model",[["FailurePart0","part"]],"done"]' >generated
"$observer" parts >plan
[ "$(cat plan)" = FailurePart0 ]
echo '["model",[["FailurePart8","part"]],"done"]' >generated
refuse parts
cp out/ProtectedNoFailure.lean out/GuardReload.lean
echo '{"report":{"entries":[{}],"source_sha256":"'"$sha"'"}}' >generated
refuse reload-result
echo module >out/GuardReload.lean
"$observer" reload-result >accepted
[ "$(head -n1 accepted)" = '1 epilogues connected' ]
echo module >out/GuardNormal7.lean
echo '{"jobs":[["frame","module"]],"report":{"entries":[{"model":"GuardNormal7","sha256":"'"$sha"'"}]}}' >generated
"$observer" normal-jobs >plan
[ "$(cat plan)" = 'frame GuardNormal7' ]
"$observer" normal-result >accepted
[ "$(head -n1 accepted)" = '1 complete normal guard checks' ]
echo changed >>out/GuardNormal7.lean
refuse normal-result
cp generated original
for edit in '.jobs[0][0]="../escape"' '.report.entries[0].model="../escape"' '.report.entries=[]'; do
    jq "$edit" original >generated
    refuse normal-jobs
done
echo 'Checked independent guard observations, both source inventories, theorem digests and 14 refusals'
