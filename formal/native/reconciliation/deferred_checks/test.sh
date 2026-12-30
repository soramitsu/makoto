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
    bin=$dir/target/debug/deferred_checks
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
# Exercise the projection independently of a particular Mach-O. The
# synthetic words and operands need not agree here. The archive reader
# additionally requires the measured body and checked operand digests.
dd if=/dev/zero of="$dir/body" bs=1416 count=1 2>/dev/null
cat >"$dir/listing" <<'LIST'
0000000000001000 <symbol>:
1000: stp x28, x27, [sp, #0x30]
1004: cbnz x10, 0x1564
LIST
jq -nc '[
    ".adc 11 15 11",".adcs 0 1 31",".add 11 3 4",".addImm 8 8 1",".addSp 144",
    ".adds 10 11 10",".andImm 4 7 255",".bCond .eq 345",".cbz false true 10 345",
    ".ccmpEqImm 1 11",".ccmpHs 2 7",".cinc 9 9 .hs",".cmn 9 8",".cmnImm 17 131072",
    ".cmp 9 8",".cmpImm 4 5",".csel 15 14 8 .ne",".cset 6 .hs",".csinc 6 8 31 .eq",
    ".imm false 13 5",".indexed false 11 5 8",".jump 345",".ldp 29 30 31 128",
    ".ldr 10 31 144",".lsr 1 2 6",".mov 0 1",".mvn 8 19",".neg 15 15",".ret",
    ".stp 28 27 31 48",".str 13 0 88",".sub 15 15 25",".subImm 3 4 2",".subSp 144",
    ".subs 2 2 16",".tbnz 6 0 345",".tst 4 255"
] + [range(63)|".jump 345"] + [range(254)|".ret"]' >"$dir/ops"
template=$audit/DeferredCode.lean.in
"$bin" project "$dir/body" "$dir/ops" "$dir/listing" "$template" >"$dir/data"
jq -jr .source "$dir/data" >"$dir/source"
test "$(digest "$dir/source")" = c610e6af389e2df2c950ac6a58a21c364709e82eec53f2a9addba41e526e2851
jq -e --arg code "$(digest "$dir/source")" --arg log "$(digest "$dir/listing")" --arg body "$(digest "$dir/body")" '
    .machine | .instructions==354 and .constructors==37 and .branches==67 and
    (.destinations|length)==67 and (.changes|length)==32 and (.invalid|length)==23 and
    .body_sha256==$body and .module_sha256==$code and .llvm_sha256==$log' "$dir/data" >/dev/null
jq '.[99]=".ret"' "$dir/ops" >"$dir/changed"
reject 'wrong branch count' project "$dir/body" "$dir/changed" "$dir/listing" "$template"
jq '.[31]=".ldr 10 31 152"' "$dir/ops" >"$dir/changed"
reject 'ineffective edit' project "$dir/body" "$dir/changed" "$dir/listing" "$template"
sed 's/@LLVM@/@LLVM@@LLVM@/' "$template" >"$dir/changed"
reject 'missing or repeated token @LLVM@' project "$dir/body" "$dir/ops" "$dir/listing" "$dir/changed"

jq -nc '[range(16)|[.,.*65535,([1000000,(.+1)*65535]|min)]] |
    {guard:"True",calls:.,gap:(.[0][2]-=1)}' >"$dir/request"
"$bin" plan "$dir/request" "$audit/DeferredPlan.lean.in" >"$dir/plan"
test "$(digest "$dir/plan")" = 482ca9a269aabdf177003669bcd72f5f65d1d121567ae7825fdf6e5cf31c47b8

"$bin" llvm "$dir/body" "$dir/listing" 4096 >"$dir/edits"
jq -e '(.listings|length)==4 and (.operands|length)==3 and
    (.words|length)==354 and (.words|unique|length)==354 and
    (.words[0]|startswith("0100")) and (.words[-1]|endswith("01000000")) and
    (.operands[1][2]|contains("x10, 0x1568"))' "$dir/edits" >/dev/null
printf 'first\nsecond\n' >"$dir/linked"
printf 'propext\n' >"$dir/log"
printf 'mix,seed\r\nretail,7\r\nbalanced,8\r\n' >"$dir/trials"
"$bin" reader "$audit/DeferredFrame.lean" "$dir/linked" "$dir/log" "$dir/trials" >"$dir/read"
jq -e '.proof[1][2]=="second\n" and .proof[2][2]=="sorryAx\n" and
    .clocks[0][2]=="mix,seed\nother,7\nother,8\n" and
    .clocks[1][2]=="mix,seed\nretail,7\n"' "$dir/read" >/dev/null

# The same data reader drives a fresh linked build and the archive audit.
# A modeled body and a replacement manifest must fail the release pins.
mkdir -p "$dir/bundle/delta-run" "$dir/observe" "$dir/proof"
printf '{}\n' >"$dir/bundle/delta-run/manifest.json"
reject 'changed delta-run manifest' audit-image "$audit" "$dir/bundle"
jq -nc '[[4096,"00"*1124],[8192,"00"*308],[12288,"00"*1416],[16384,"00"*4]]' >"$dir/observe/code"
reject 'different deferred batch' audit-parts "$audit" "$dir/observe"
cp "$dir/ops" "$dir/observe/ops"
cp "$dir/body" "$dir/observe/body"
reject 'changed deferred LLVM operands' audit-deferred "$audit" "$dir/observe"

printf '{"Second":0,"First":0}' >"$dir/modules"
printf '{"First":"a","Second":"b"}' >"$dir/emitted"
"$bin" audit-select "$audit" "$dir/modules" "$dir/emitted" >"$dir/sources"
test "$(cat "$dir/sources")" = '{"Second":"b","First":"a"}'
printf '[%s,{"instructions":354}]\n' "$(cat "$dir/sources")" >"$dir/observe/result"
"$bin" audit-stage "$dir/observe" "$dir/proof" >"$dir/order"
printf 'Second\nFirst\n' >"$dir/expected"
cmp "$dir/expected" "$dir/order"
test "$(cat "$dir/proof/First.lean")" = a
test "$(cat "$dir/proof/Second.lean")" = b

printf 'Lean (version 4.30.0, fixture)\n' >"$dir/observe/version"
printf '{"prior_test":true}' >"$dir/proof/report.json"
printf "'NiuePay.Batch.validBatch' depends on axioms: [propext, Quot.sound]\n" >"$dir/proof/RoomComplete.log"
"$bin" audit-meta "$dir/observe" "$dir/proof" >"$dir/metadata"
jq -e '.machine.instructions==354 and .prior.prior_test and .lean=="Lean (version 4.30.0, fixture)"' \
    "$dir/metadata" >/dev/null
printf "'NiuePay.Batch.validBatch' depends on axioms: [propext]\n" >"$dir/proof/RoomComplete.log"
if "$bin" audit-meta "$dir/observe" "$dir/proof" >"$dir/out" || test -s "$dir/out"; then
    echo "accepted changed RoomComplete axioms" >&2
    exit 1
fi
printf '{"earlier":true}' >"$dir/proof/deferred-report.json"
"$bin" audit-caller-meta "$dir/observe" "$dir/proof" >"$dir/metadata"
jq -e '.prior.earlier and .caller.instructions==354' "$dir/metadata" >/dev/null


# Compare the caller's inherited module tree and all three artifacts of
# each new module. A relabeled trial block must still be detected.
mkdir -p "$dir/offline/input" "$dir/base" "$dir/copy"
cp "$dir/observe/result" "$dir/offline/input/"
printf '{"lean":"Lean archive version"}' >"$dir/base/deferred-report.json"
cp "$dir/base/deferred-report.json" "$dir/copy/"
"$bin" audit-offline-caller "$dir/offline/input" "$dir/copy" >"$dir/offline/meta"
jq -e '.lean=="Lean archive version" and .caller.instructions==354' "$dir/offline/meta" >/dev/null
cmp "$dir/sources" "$dir/offline/input/sources"
for name in First Second; do
    for ext in lean olean log; do
        printf '%s\n' "$name" >"$dir/copy/$name.$ext"
    done
done
: >"$dir/copy/caller-report.json"
"$bin" offline-caller-inventory "$dir/offline" "$dir/copy" "$dir/base" >/dev/null
: >"$dir/copy/extra.log"
reject 'caller proof inventory' offline-caller-inventory "$dir/offline" "$dir/copy" "$dir/base"
rm "$dir/copy/extra.log"
: >"$dir/copy/deferred-report.json"
reject 'changed batch rebuild' offline-caller-inventory "$dir/offline" "$dir/copy" "$dir/base"
jq -nc '[["mix",3,[range(120)|[.,3,4,5]]]]' >"$dir/offline/baseline"
jq '.[0][0]="other"' "$dir/offline/baseline" >"$dir/offline/observed"
reject 'incomplete or repeated clocks' offline-trials "$dir/offline"
jq '.[0][2][0][0]=1' "$dir/offline/baseline" >"$dir/offline/observed"
"$bin" offline-trials "$dir/offline" >/dev/null
jq '.[0][2]|=.[1:]' "$dir/offline/baseline" >"$dir/offline/observed"
reject 'incomplete or repeated clocks' offline-trials "$dir/offline"

cp "$dir/edits" "$dir/offline/llvm"
cp "$dir/read" "$dir/offline/edits"
"$bin" offline-edits "$dir/offline" >"$dir/offline/labels"
"$bin" offline-controls "$dir/offline" >"$dir/offline/controls"
jq -e '.word_edits==354 and .other_edits[8]=="omitted" and .total==367' "$dir/offline/controls" >/dev/null
test "$(cat "$dir/offline/proof-reason1")" = "unexpected dependencies in DeferredLinked"
test -f "$dir/offline/word353" && test ! -e "$dir/offline/word354"
