#!/bin/sh
# Archived measurements are optional. Use independent modeled inputs here.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$dir/"
    "${KAMOTSU:-kamotsu}" --package "$dir" build >&2
    bin=$dir/target/debug/caller_checks
else
    bin=$1
fi
digest() {
    if command -v sha256sum >/dev/null; then sha256sum "$1" | cut -c1-64
    else shasum -a 256 "$1" | cut -c1-64
    fi
}

reject() {
    reason=$1
    shift
    if "$bin" "$@" >"$dir/out" 2>"$dir/error"; then
        echo "accepted a change to $reason" >&2
        exit 1
    fi
    grep -Fxq "$reason" "$dir/error"
    test ! -s "$dir/out"
}
audit=$here/..
# The six complete prefixes include both edge directories, then each
# timing stage in measurement order. Compare the original declarations.
cat >"$dir/harness" <<'JSON'
{"references":["delta","difference"],"sources":["selfcheck.rs"],"files":["trials.csv"],"runs":["first","repeat"]}
JSON
while read -r stage n hash; do
    "$bin" scope "$stage" "$dir/harness" >"$dir/plan"
    jq -e --argjson n "$n" '(.folders|length)==$n and (.stages|length)==($n-2)' "$dir/plan" >/dev/null
    jq -jr .declaration "$dir/plan" >"$dir/declaration"
    test "$(digest "$dir/declaration")" = "$hash"
done <<'HASHES'
matched-first 3 f6ec5fb19eecb07de03347ea0c2332d96ace24efff45996366a8f86e0ced70ac
per-row-first 4 176e2e77a96b29cee9986241cac87697fb15887ae58d44b533a1f9066f5ba57d
per-row-repeat 5 fb1fe58f402e0fdb2435dac081dce9b6a98b083a5d1605f98cf64130b672200b
slices 6 a563e1bb469dd473dfab79d11151ca4c8443d6d40f2f2abe0c1473c51feca723
matched-chain 7 c48aff3b913d91089493b32d9580d74a9463d10fb8282c040ad72744f33bb069
chains 8 aebb95f1a904449cb45ab01722aad1d3ebb47031c64a3ef9aa30be3c57b86cf1
HASHES
jq -e '.files | index("study/comparisons/difference/chain/repeat/trials.csv") != null' "$dir/plan" >/dev/null
reject 'unknown timing scope' scope custom "$dir/harness"

# The fixture exercises projection only. The real caller reader checks
# the extracted adapter, closure, call schedule and bit classifications.
dd if=/dev/zero of="$dir/adapter" bs=308 count=1 2>/dev/null
dd if=/dev/zero of="$dir/raw" bs=1124 count=1 2>/dev/null
jq -nc '{
    adapter:4096, batch:8192, bl:0, start:2048, panic:12288, guard:"True",
    prints:["signedExact","relocate","endian","binding","linkedCall","inputs","singleBit"],
    calls:[range(16) | [(if .==0 then 19 elif .==1 then 33 else . * 16+20 end), . * 65535,
                       ([1000000, ((.+1) * 65535)]|min)]],
    alternate:[range(281)|0],
    lean_edits:[[14,5],[15,5],[16,16],[17,5],[18,5],[19,0],[20,0],[21,0],[22,0],[23,0],[24,16],[25,5],[26,10],[27,5],[32,16],[46,5],[50,5],[54,5],[56,5],[248,6],[249,0],[254,5],[258,5],[260,5],[278,0],[279,0],[280,0]]
}' >"$dir/plan"
"$bin" common "$dir/adapter" "$dir/plan" "$audit/Wrapper.lean.in" "$audit/Chunks.lean" \
    "$audit/Timed.lean.in" "$audit/AdapterCall.lean.in" >"$dir/common"
for name in Wrapper Timed AdapterCall; do
    jq -jr --arg name "$name" '.[$name]' "$dir/common" >"$dir/$name.lean"
done
"$bin" image "$dir/raw" "$dir/plan" "$audit/DeferredImage.lean.in" >"$dir/DeferredImage.lean"
while read -r name hash; do
    test "$(digest "$dir/$name.lean")" = "$hash"
done <<'HASHES'
Wrapper 5d888025b0f4da5ea3d3a3efb54ec462383ffe0fd69bd7c811f05830f9b3aa8d
Timed cbe78e372cb4cf6e546b6c542921964b278737f0072cca20605ccb995f0afd7c
AdapterCall 79661f1460e3a3c79278547a391c78dc2a7a57c8c2c4d565b0ad3050ec33e177
DeferredImage 42ba00240e5bb0186d8c0545ec8b2608a9b30ba8baee0cecc62640b2935f7dc1
HASHES
sed 's/@WORDS@/@WORDS@@WORDS@/' "$audit/DeferredImage.lean.in" >"$dir/changed"
reject 'missing or repeated token @WORDS@' image "$dir/raw" "$dir/plan" "$dir/changed"

for name in Instructions Decode Machine ColumnMemory RecordMemory ByteBatch DescriptorMemory \
        AdapterExit AdapterGuard ClosureFrame ClosureCalls ClosureMemory DeferredRecord DeferredView \
        DeferredKeep DeferredSlots DeferredPath DeferredPreserve DeferredReturn DeferredHandoff \
        DeferredSend DeferredSequence DeferredPrefix DeferredTrace DeferredVerdict DeferredFailure \
        Wrapper Timed AdapterCall DeferredImage; do
    file=$audit/$name.lean
    if [ -f "$dir/$name.lean" ]; then file=$dir/$name.lean; fi
    jq -Rs --arg name "$name" '{($name):.}' "$file"
done | jq -s add >"$dir/modules"
printf 'propext\n' >"$dir/log"
printf 'header\nretail,1,MR,1,2,3,4\n' >"$dir/slice"
printf 'header\n1,MCR,1000000,1,2,3,4,5,6\n' >"$dir/chain"
jq '{image:.}' "$dir/plan" >"$dir/meta"
"$bin" reader "$dir/meta" "$dir/modules" "$dir/log" "$dir/slice" "$dir/chain" >"$dir/edits"
jq -e '(.proof|length)==8 and .proof[-1][2]=="sorryAx\n" and .schedule.image.calls[0][2]==65534
    and (.clocks|length)==4 and (.tie|length)==120 and .tie[59][1]==12 and .tie[60][1]==9' "$dir/edits" >/dev/null
printf '{}\n' >"$dir/manifest"
"$bin" prefix "$dir/manifest" "$dir/slice" | jq -e '.==["{}\n ","header\n"]' >/dev/null
