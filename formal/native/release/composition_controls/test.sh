#!/bin/sh
# Exercise both input layouts and the reason checks without a release archive.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/composition-check.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" -eq 1 ]; then
    case $1 in /*) check=$1 ;; *) check=$PWD/$1 ;; esac
else
    cp -R "$here/src" "$here/Kamotsu.toml" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    check=$tmp/target/debug/composition_controls
fi
cd "$tmp"
sources=$here/sources.json
mkdir data jobs expanded
jq -r '.. | strings' "$sources" | while IFS= read -r file; do
    mkdir -p "data/$(dirname "$file")"
    echo '{}' > "data/$file"
done
echo '{"sites":[{"outcome":"ok"}]}' > data/forward/domains.json
echo '{"sites":[{"caller":"a"}]}' > data/frame/domains.json
echo '{"internal_sites":[{"callee":"b"}]}' > data/text/text-imports.json
echo '{"memory_sites":[{"target":42}]}' > data/text-fixtures/domains.json
echo '{"sites":[{}]}' > data/memory/memory-domains.json
echo '{"sites":[{}]}' > data/probes/probes.json
echo '{"image_sha256":"original"}' > data/guards/guards.json
echo '{"fns":[{"requires":[]},{"requires":[1,2]}]}' > core
echo '{"core":"x"}' > data/source/norito.ofuda
"$check" archive "$PWD/jobs" "$PWD/data" "$sources" core
jq -e '.forward.sites == []' jobs/site0 >/dev/null
jq -e '.memory.sites == []' jobs/site1 >/dev/null
jq -e '.probes.sites == []' jobs/site2 >/dev/null
jq -e '.text.internal_sites[0].callee == "another"' jobs/site3 >/dev/null
jq -e '.frame.sites[0].caller == "another"' jobs/site4 >/dev/null
jq -e '.text_fixtures.memory_sites[0].target == 0' jobs/site5 >/dev/null
jq -e '.forward.sites|map(.outcome)==["ok","unreachable"]' jobs/site6 >/dev/null
jq -e 'has("sha")|not' jobs/index0 >/dev/null
jq -e '.sha.sha256==("0"*64)' jobs/index1 >/dev/null
hash=$(shasum -a 256 jobs/other-report.json | cut -d' ' -f1)
jq -e --arg h "$hash" '.guards.sha256==$h' jobs/index2 >/dev/null
jq -e '.mutation' jobs/other-core.json >/dev/null
jq -e '.fns[1].requires == [1]' jobs/other-contract.json >/dev/null
jq -e '.core==("sha256:"+("0"*64))' jobs/swapped-ofuda.json >/dev/null
jq -e '.kind=="verify" and .ofuda=="wrong"' jobs/swapped-verifier.jsonl >/dev/null

mkdir protected-guards
echo '{"entries":[{"failure":10},{"failure":20}]}' > body
echo '{"entries":[{"name":"a"}]}' > reload
echo '{"entries":{"a":{},"b":{}},"linked_guard_proof_sha256":"original"}' > typed
echo '{"pins":{"norito":{"sha256":"old"}}}' > revision
echo '[(10, 256)]' > protected-guards/GuardFailureCalls.lean
echo '[{"failure_pc":10,"failure_word":256}]' > protected-guards/failure-sites.json
jq '.source.revision_receipt={file:"revision",repositories:{norito:"repository"}} |
    .protected_guards={body:{file:"body"},reload:{file:"reload"},typed:{file:"typed"}}' jobs/manifest > index
"$check" index "$PWD/expanded" "$PWD" "$sources" core index
cmp jobs/original expanded/original
jq -e '.body.entries|map(.failure)==[20,10]' expanded/guard0 >/dev/null
jq -e '.typed.entries=={"b":{}}' expanded/guard1 >/dev/null
jq -e '.typed.linked_guard_proof_sha256==("0"*64)' expanded/guard2 >/dev/null
jq -e '.pins.norito.sha256==("0"*64)' expanded/swapped-qualification.json >/dev/null
jq -e --arg p "$PWD/repository" '.source.revision_receipt.repositories.norito==$p' expanded/index7 >/dev/null
grep -Fq "(10, $((0xd503201f)))" expanded/wrong.lean

cat > jobs/observations <<'JSON'
{"original":null,"site0":"no call-site proof","site1":"no call-site proof","site2":"incomplete Darwin",
 "site3":"on callee","site4":"on caller","site5":"on target","site6":"inconsistent reachability",
 "index0":"incomplete","index1":"report changed","index2":"mixed proof images","index3":"unreviewed Core table",
 "index4":"changed executable Core or contract: fns","index5":"signed Core differs","index6":"independent verifier did not accept"}
JSON
"$check" finish jobs > summary
jq '. + {index7:"pinned Git source snapshot changed",guard0:"failure PC differs",guard1:"incomplete typed",
    guard2:"disjoint",wrong:"decide returned false"}' jobs/observations > expected
cp expected expanded/observations
"$check" finish expanded > full
test "$(wc -l < full)" -eq 3
reject() {
    if "$check" "$@" > partial 2> log || [ -s partial ]; then
        echo "unexpected acceptance of $1" >&2
        exit 1
    fi
}
for change in '.original="refused"' '.site1=null' '.index1="wrong"' '.index4=.index3' '.guard0=""' 'del(.index7)' '.wrong="false"' '.wrong="decide"' '.other=true'; do
    jq "$change" expected > expanded/observations
    reject finish expanded
done
mkdir missing repeated
echo '{"fns":[{"requires":[]}]}' > no-contract
reject archive "$PWD/missing" "$PWD/data" "$sources" no-contract
echo '[(10, 256), (10, 256)]' > protected-guards/GuardFailureCalls.lean
reject index "$PWD/repeated" "$PWD" "$sources" core index
echo 'Checked call-site, source, revision and protected-guard controls and eleven invalid inputs.'
