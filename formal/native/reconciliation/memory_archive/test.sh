#!/bin/sh
# Exercise the profile and filesystem checks without the 823-module archive.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    bin=$tmp/target/debug/memory_archive
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$tmp"
fixture=$here/fixtures
reports=$here/../memory_reports/fixtures
rejected=0
reject() {
    reason=$1
    shift
    rc=0
    "$bin" "$@" >out 2>err || rc=$?
    test "$rc" = 1
    test ! -s out
    test "$(cat err)" = "$reason"
    rejected=$((rejected + 1))
}
verify() { test "$(shasum -a 256 "$1" | cut -c1-64)" = "$2"; }

"$bin" options --archive 'prior bundle' --memory extension --controls >out
test "$(cat out)" = '{"archive":"prior bundle","controls":true,"memory":"extension"}'
"$bin" options --archive a --out b --sail=c --snapshot d --sources-only >out
"$bin" options --archive a --out b --extension c --lean-bin d --jobs 20 >cold
"$bin" options --archive a --out b --extension c --lean-bin d --objects e >warm
reject 'missing --archive' options --controls --memory b
reject '' options --controls --archive a --memory b --jobs 1
reject '' options --archive a --out b --extension c --sail d --snapshot e --sources-only
reject 'pass --sail and --snapshot together' options --archive a --out b --sail c --sources-only
reject 'supply --lean-bin or select --sources-only' options --archive a --out b --extension c
reject 'expected --jobs in 1..20' options --archive a --out b --extension c --lean-bin d --jobs 21
reject '--objects requires single-worker replay' options --archive a --out b --extension c --objects e --sources-only
reject '--objects requires single-worker replay' options --archive a --out b --extension c --lean-bin d --objects e --jobs 2

version='Lean (version 4.30.0, fixture)'
"$bin" summary warm "$version" 48 >receipt
head -n 1 receipt >line
verify line be417544be2c3676b4e86fe9340b106e2d4e58159554a85e6c8076250bb822fb
"$bin" summary cold "$version" 48 >receipt
head -n 1 receipt >line
verify line 13a2a7063631ed9284ca162ea4d2e370d8070d6c3189f35527e6506e3748eeae
reject 'requires Lean 4.30.0' version 'Lean (version 4.30.1, fixture)'
reject 'different extension report count' summary cold "$version" 47
reject 'different extension reports' reports "$reports/reports.json"
reject 'changed memory dependency reports' dependency 48 "$reports/reports.json"

printf '["A","B"]' >keys
printf '["B","A"]' >reverse
printf '["A"]' >short
test "$("$bin" connected keys reverse)" = ok
test "$("$bin" cached keys reverse)" = ok
reject 'changed prior closure' prior keys
reject 'unused proof module' connected keys short
reject 'different prior reports' cached keys short
printf '["A","A"]' >repeat
reject '' cached repeat repeat

mkdir local staged
for suffix in '' Bound UXTX Bytes Proof Parts Lower Alignment Sites Run; do
    echo 'import Std' >"local/MemoryCalls$suffix.lean"
done
"$bin" source local "$fixture/generated.json" >modules
verify modules 17264f08056c60657532eeee6936453d01adc8bc7b29ddbb30f410bcc2d0354c
reject 'different memory extension' extension local keys modules
rm local/MemoryCallsRun.lean
reject 'missing module MemoryCallsRun' source local "$fixture/generated.json"
reject 'different generated modules' source local modules
"$bin" stage staged modules >schedule
verify schedule fffa9a5308d87d36594136fe3f6ce4aff364ef592f92c7790b0dd5cd4d1e7ba4
reject '' stage staged modules
reject '' logs staged
while IFS= read -r name; do printf 'OK\r\n' >"staged/$name.log"; done <schedule
"$bin" logs staged >logs
verify logs 156c197d83308017195b4c1303bf8e764e9f09a3e2871f85e6a13e371c9f76ad
"$bin" probes modules "$reports/reports.json" "$reports/edits.json" >probes
verify probes 1ee4487a21e29b1983fe595da29b92c65b09dd1c2586a49a4c61797ab6e36af8
sed 's/plus/missing/' modules >bad
reject 'missing mutation target MemoryCallsObserved' probes bad "$reports/reports.json" "$reports/edits.json"

"$bin" metadata "$fixture/metadata.json" "$fixture/pairs.json" >inputs
verify inputs 401f031a2d351f485a26d6320d7448fc8481b8344c65e8f89c4386eefc76b2ed
sed 's/103/102/' "$fixture/metadata.json" >bad
reject '' metadata bad "$fixture/pairs.json"
sed 's/null/"missing"/' "$fixture/pairs.json" >bad
reject '' metadata "$fixture/metadata.json" bad

mkdir cache
printf '{"A":"import Std\\n"}' >files
reject 'missing cache source A' cache cache files
echo 'changed' >cache/A.lean
reject 'different cached source A' cache cache files
echo 'import Std' >cache/A.lean
reject 'missing object A' cache cache files
: >cache/A.olean
reject 'missing object A' cache cache files
echo 'untrusted bytes' >cache/A.olean
test "$("$bin" cache cache files)" = ok
rm cache/A.olean
ln -s A.lean cache/A.olean
reject 'missing object A' cache cache files
mv cache/A.lean cache/actual
ln -s actual cache/A.lean
reject 'missing cache source A' cache cache files
printf '{"../A":"escape"}' >bad
reject 'invalid module ../A' cache cache bad
echo "Checked source assembly, cache metadata, probes and receipts. Rejected $rejected invalid inputs."
