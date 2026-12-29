#!/bin/sh
# Generate a proof plan with the golden Core and small synthetic questions.
# No Lean proof is claimed for these artificial matrices and receipts.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
root=$(CDPATH='' cd -- "$here/../../.." && pwd)
s1=$root/formal/lean/audit/S1
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    bin=$(sh "$s1/service_build.sh" s1_transfer "$tmp")
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$tmp"
mkdir transfer job
tr -d '\n' <"$root/crates/makoto-core/tests/golden/transfer.core.json" >transfer/core.json
"$bin" pin transfer/core.json
reject() {
    rc=0
    "$bin" "$@" >partial 2>err || rc=$?
    test "$rc" = 1 && test ! -s partial || exit 1
}
generate() { "$bin" generate transfer "$here/templates" "$s1/TransferKernel.lean" job; }
refuse() { reject generate transfer "$here/templates" "$s1/TransferKernel.lean" job; }
reject pin "$root/crates/makoto-core/tests/golden/transfer.core.json"
printf '0\n0\n0\n0\n0\n0\n1\n2\n2\n15\n' >transfer/counts
echo '{"DataExampleFiles":"independent parent"}' >job/parents
hash=sha256:0000000000000000000000000000000000000000000000000000000000000000
for i in 6 7 8 9; do
    case $i in 6) count=1;; 7|8) count=2;; 9) count=15;; esac
    j=0
    while [ "$j" -lt "$count" ]; do
        printf '%s %s 0\nquestion\n[[[1]],[[2,3],[4,5]],[[1]],[[6,7]]]\n' "$i" "$j" >>job/proposals
        printf '{"id":"%s.%s","base":"%s","goal":"%s","translation":"direct","profile":"makoto-linear/3","weights":[[1],[0,1],[1],[1]]}' \
            "$i" "$j" "$hash" "$hash" >"transfer/$i.$j.cert"
        j=$((j+1))
    done
done
cp transfer/6.0.cert original
cp job/proposals lines
for filter in '.translation="pruned"' '.profile="makoto-linear/4"' '.weights[0]=[2]' \
              '.weights[0]=[0]' '.weights[1]=[1]' '.weights=[]' '.goal="unknown"'; do
    jq -c "$filter" original >transfer/6.0.cert
    refuse
done
cp original transfer/6.0.cert
sed '1s/^6/7/' lines >job/proposals
refuse
sed '3s/\[\[1\]\]/[[false]]/' lines >job/proposals
refuse
sed '$d' lines >job/proposals
refuse
cp lines job/proposals
generate >all
test "$(cat job/arithmetic)" = '{"branches":80,"calls":3}'
test "$(wc -l <job/modules)" -eq 33
test "$(tail -1 job/modules)" = TransferComplete
jq -e 'length==40 and (.TransferCall00|contains(":= [[4,5]]")) and
       (.TransferCall01|contains(":= [[6,7]]")) and (.TransferCall02|contains(":= [[1]]")) and
       (.TransferProof6_0|startswith("import TransferInputs6\nimport TransferCall02\nimport TransferCall00\nimport TransferCall01\n\n")) and
       (.TransferProof6_0|split("TransferCall02_invoked")|length)==3 and
       (.TransferInputs5|contains("List Receipt := []")) and
       (.TransferInputs9|contains("rec9_14"))' all >/dev/null
echo '{"audit":["Audited 5"],"inputs":{},"replay":{}}' >job/verified
echo '{"counts":[0,0,0,0,0,0,1,2,2,15]}' >job/release
cp "$s1/TransferProbe.lean" .
"$bin" report . job >out
jq -e --arg hash "$(shasum -a 256 TransferProbe.lean | cut -d' ' -f1)" \
    '.probe==$hash and .arithmetic.calls==3 and .transfer.counts[9]==15' out >/dev/null
echo '{"counts":[]}' >job/release
reject report . job
for n in 0 9 -1 abc; do
    if sh "$s1/transfer_kernel.sh" --work unexpected --checked . --transfer unused \
        --core transfer/core.json --jobs "$n" >/dev/null 2>&1; then exit 1; fi
    test ! -e unexpected
done
echo 'Checked 20 receipts, stable call ordering, repeated branches, report binding and refusal controls.'
