#!/bin/sh
# Uses only data. These tests do not require an ARM host, Lean or LLVM.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$dir/"
    "${KAMOTSU:-kamotsu}" --package "$dir" build >&2
    bin=$dir/target/debug/llvm_batch
else
    bin=$1
fi
reject() {
    reason=$1
    shift
    if "$bin" "$@" >"$dir/out" 2>"$dir/error"; then
        echo "accepted invalid $1 input" >&2
        exit 1
    fi
    test ! -s "$dir/out"
    grep -F -- "$reason" "$dir/error" >/dev/null
}
one() {
    printf '%s' "$1" >"$dir/text"
    test "$("$bin" one "$2" 4096 "$3" "$4" "$dir/text")" = "$5"
}
bad() {
    printf '%s' "$1" >"$dir/text"
    reject "$5" one "$2" 4096 "$3" "$4" "$dir/text"
}
one 'sub sp,sp,#128' 0 179 0 '.enter128'
one 'add sp,sp,#0x70' 0 182 0 '.leave'
one 'mov w8,#-1' 0 182 0 '.movImm 8 4294967295'
one 'mov x8,#-1' 0 182 2147483648 '.movImm 8 18446744073709551615'
one 'str x1, [sp, #-8]' 0 182 0 '.memory false 1 31 -8'
one 'b.hi 0x1010' 1 290 0 '.higher 4'
one 'subs x9,x8,x7' 2 280 0 '.subs 9 8 7'
one 'ccmp x14,x27,#0x0,hs' 3 280 0 '.ccmpHs 14 27'
bad 'b.hi 0x1010' 0 182 0 'invalid LLVM'
bad 'ccmp x14,x27,#0x0,hs' 2 280 0 'invalid LLVM'
bad 'sub sp,sp,#128' 0 182 0 'wrong frame size'
bad 'mov x9,#1' 0 182 0 'wrong MOV'
bad 'tbnz w1,#3,0x1003' 0 182 0 'bad branch destination'
bad 'b.eq 0x12d8' 0 182 0 'bad branch destination'
bad 'ldr x1,[x2,x3,lsl #2]' 0 182 0 'invalid LLVM'
bad 'mov x1,x2; sorry' 0 182 0 'invalid LLVM'
printf '\041\000\000\124\300\003\137\326' >"$dir/raw"
cat >"$dir/input" <<'LIST'
0000000000001000 <_makoto_23niue_fee_reconciliation_14reconciliation_record_batch>:
1000: 54000021   b.ne 0x1004 <target>
1004: c0 03 5f d6 ret // exit
LIST
test "$("$bin" listing 0 4096 2 "$dir/input" "$dir/raw")" = '[".bCond .ne 1",".ret"]'
tail -n 2 "$dir/input" >"$dir/rows"
test "$("$bin" rows 4 4096 2 "$dir/rows" "$dir/raw")" = '["b.ne 0x1004","ret"]'
reject 'LLVM symbol mismatch' listing 0 4096 2 "$dir/rows" "$dir/raw"
sed 's/1004:/1008:/' "$dir/input" >"$dir/bad"
reject 'bad LLVM row 1' listing 0 4096 2 "$dir/bad" "$dir/raw"
sed 's/5f d6/5f d7/' "$dir/input" >"$dir/bad"
reject 'LLVM byte mismatch at 1' listing 0 4096 2 "$dir/bad" "$dir/raw"
head -n 2 "$dir/input" >"$dir/bad"
reject 'wrong LLVM row count' listing 0 4096 2 "$dir/bad" "$dir/raw"
# In the deferred grammar even MOV width comes solely from the listing.
# Keep opcode/address validation separate from the Lean word decoder.
test "$("$bin" listing 5 4096 2 "$dir/input" "$dir/raw")" = '[".bCond .ne 1",".ret"]'
one 'sub sp,sp,#144' 5 354 0 '.subSp 144'
one 'stp x29, x30, [sp, #0x80]' 5 354 0 '.stp 29 30 31 128'
one 'ldr x10, [x0]' 5 354 0 '.ldr 10 0 0'
one 'mov w10, #0x2' 5 354 4294967295 '.imm true 10 2'
one 'cmn x17,#32,lsl #12' 5 354 0 '.cmnImm 17 131072'
one 'ccmp w1,#0xa,#0,eq' 5 354 0 '.ccmpEqImm 1 10'
one 'ccmp x2,x6,#0,hs' 5 354 0 '.ccmpHs 2 6'
one 'csinc x4,x5,xzr,eq' 5 354 0 '.csinc 4 5 31 .eq'
one 'b.hi 0x1200' 5 354 0 '.bCond .hi 128'
one 'cbnz x10, 0x1564' 5 354 0 '.cbz false true 10 345'
bad 'b.hi 0x1001' 5 354 0 'bad deferred branch'
bad 'cbz x1,0x1588' 5 354 0 'bad deferred branch'
bad 'ldr x0,[x31,#4]' 5 354 0 'invalid base register'
bad 'tbz w1,#1,0x1004' 5 354 0 'unsupported deferred'
bad 'ccmp w1,#10,#1,eq' 5 354 0 'unsupported deferred'
bad 'mov x0,#-1' 5 354 0 'unsupported deferred'
echo 'Checked the five operand dialects, both LLVM encodings and eighteen refusals.'

# Retained listings from two synthetic ARM64 images with the published
# selector landmarks. Their raw bytes cannot pass the production digest gate.
for family in room grouped; do
    if [ "$family" = room ]; then variant=Room; else variant=Grouped; fi
    template="$here/../${variant}Entry.lean.in"
    fixture=$here/fixtures/$family
    xxd -r -p "$fixture.hex" >"$dir/words"
    set -- entry-rows "$family" 4294968064 "$dir/words"
    "$bin" "$@" "$fixture-llvm.txt" "$fixture-changed.txt" "$template" >"$dir/pair"
    head -n 1 "$dir/pair" | jq -cS . >"$dir/header"
    cmp "$dir/header" "$fixture.json"
    tail -n +2 "$dir/pair" >"$dir/module"
    test "$(shasum -a 256 "$dir/module" | cut -c1-64)" = "$(jq -r .module_sha256 "$fixture.json")"

    sed 's/cmp x9, x8/cmp x6, x8/' "$fixture-llvm.txt" >"$dir/bad"
    reject 'unexpected selector' "$@" "$dir/bad" "$fixture-changed.txt" "$template"
    sed 's/cmp x8, x8/cmp x9, x8/' "$fixture-changed.txt" >"$dir/bad"
    reject 'different selector operands' "$@" "$fixture-llvm.txt" "$dir/bad" "$template"
    reject 'LLVM byte mismatch' "$@" "$fixture-llvm.txt" "$fixture-llvm.txt" "$template"
    reject 'invalid LLVM' "$@" "$fixture-llvm.txt" "$fixture-changed.txt" "$dir/rows"

    ns=NiuePay.A64.$variant
    {
        echo "'$ns.endian' depends on axioms: [propext]"
        echo "'$ns.llvmInventory' does not depend on any axioms"
        for name in selector fastIff checkedIff; do
            echo "'$ns.$name' depends on axioms: [propext, Classical.choice, Quot.sound]"
        done
    } >"$dir/log"
    "$bin" entry-axioms "$family" "$dir/log" >"$dir/deps"
    jq -r '.[]' "$dir/deps" | cmp - "$dir/log"
    sed 's/selector/selectorX/' "$dir/log" >"$dir/bad"
    reject 'unexpected selector dependencies' entry-axioms "$family" "$dir/bad"
    echo sorry >>"$dir/log"
    reject 'incomplete entry proof' entry-axioms "$family" "$dir/log"
done
echo 'Checked both batch selectors, 36 operand changes, generated modules and dependency logs.'
