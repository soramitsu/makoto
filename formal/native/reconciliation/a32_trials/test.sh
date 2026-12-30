#!/bin/sh
# Fixture digests are from the independent reference generator. The
# linked object and its full input archive are checked by integrated_proof.py --run-a32.
set -eu
KAMOTSU=${KAMOTSU:-kamotsu}
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
if [ "$#" = 0 ]; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$tmp/"
    "$KAMOTSU" --package "$tmp" build >&2
    bin=$tmp/target/debug/a32_trials
else
    bin=$1
fi
cd "$tmp"
matches() {
    test "$(shasum -a 256 "$1" | cut -d' ' -f1)" = "$2"
}
reject() {
    if "$bin" "$@" > out 2>error || [ -s out ]; then
        echo "Unexpected acceptance of $*" >&2
        exit 1
    fi
    test -s error
}
rows=$here/samples.json
"$bin" harness "$rows" "$here/fixture.model" "$here/fixture.abi" "$here/Headers.c.in" "$here/Main.c.in" > driver
matches driver 24bf0faf28e419a1d923e8022d895499fa3cc0795a8723be18bdd1e2240fa072
for edit in 's/zSRType_ASR/Other/' '/uint64_t zR30;/d' '/unit zexecute_aarch32_instrs_ADC(/d'; do
    sed "$edit" "$here/fixture.model" > model
    reject harness "$rows" model "$here/fixture.abi" "$here/Headers.c.in" "$here/Main.c.in"
done
"$bin" baseline "$rows" > packet
matches packet c8c9c91ab88e5b91709501a54eb77a3a798ea2cd64d98436a1ae767a6117d1c1
"$bin" clamped "$rows" > packet
matches packet 8bb4c3fce33ca8ff4ca6aa0f12cd524d4a500826cc6f09e3ca5ee278f04bb7fb
for edit in 'del(.[0].limits[1])' '.[0].parameters[0][0]="missing"' '.[0].limits[0]=0' \
            '.[0].source=["finish",[["put",15,0]]]' \
            '.[0].source=["finish",[["put",0,["shift",0,4,0,1]]]]' \
            '.[0].source=["finish",[["put",0,["shift",0,2,256,1]]]]' \
            '.[0].source=["finish",[["pc",1]]]'; do
    jq -c ".[2:3] | $edit" "$rows" > bad
    reject baseline bad
    reject clamped bad
done
echo '[[0,"A",1,"normal"],[3,"B",5,"pc"]]' > labels
printf abcdef > expected
test "$("$bin" compare labels expected expected)" = ok
printf abcdgf > changed
reject compare labels changed expected
grep -Fq 'native disagreement B input 5 pc byte 1, 6766 expected 6566' error
printf ab > changed
reject compare labels changed expected
grep -Fq 'native disagreement A input 1 normal byte 2,  expected 63646566' error
echo 'A32 baseline, clamped and first-difference controls passed.'
