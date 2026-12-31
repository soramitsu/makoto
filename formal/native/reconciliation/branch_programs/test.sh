#!/bin/sh
# Exercise both translations and the independent instruction reader.
set -eu
export LC_ALL=C
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$d/"
    "${KAMOTSU:-kamotsu}" --package "$d" build >&2
    bin=$d/target/debug/branch_programs
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd -P)/$(basename "$1")
fi
cd "$d"
reject() {
    rc=0
    "$bin" "$@" >out 2>err || rc=$?
    test "$rc" = 1
    test ! -s out
    grep -Fx 'invalid branch program' err >/dev/null
}
cat >sail <<'INPUT'
[
 [["target","branch_type","branch_conditional"],[
  ["eval",["call","Hint_Branch",[["var","branch_type"]]]],
  ["test",["==",["var","branch_type"],["var","BranchType_RET"]],3],
  ["jump",3],
  ["assign","addr",["call","AArch64_BranchAddr",[["slice",["var","target"],["lit","0x3f"],["lit","0b0"]],["var","PSTATE.EL"]]],true],
  ["eval",["call","sail_branch_announce",[["var","addr"]]]],
  ["assign","_PC",["var","addr"],false],
  ["eval",["call","return",[]]]]],
 [["branchtype","branch_conditional"],[
  ["eval",["call","SPEBranch",[["var","branch_conditional"]]]]]]
]
INPUT
cat >c <<'INPUT'
[
 [["branch_type","branch_conditional","target"],[
  ["declare","tmp","unit"],
  ["assign","tmp",["call","zHint_Branch",[["var","zbranch_type"]]],false],
  ["eval",["call","RECREATE:sail_int",[["ref","zghz310"]]]],
  ["eval",["call","length_lbits",[["ref","zghz310"],["var","ztarget"]]]],
  ["eval",["call","sail_assert",[["var","true"],["string","\"src/v8_base.sail:22.4-22.5\""]]]],
  ["eval",["call","zsail_branch_announce",[["var","ztarget"]]]],
  ["assign","z_PC",["lit","18446744073709551615"],false],
  ["return",["var","UNIT"]]]],
 [["branchtype","branch_conditional"],[
  ["eval",["call","zSPEBranch",[["var","zbranch_conditional"]]]]]]
]
INPUT
for mode in sail c; do
    "$bin" "$mode" "$mode" >"$mode.out"
    "$bin" render "$mode.out" >"$mode.render"
done
jq '.[1]' sail >one
"$bin" fall one >actual
jq -cj '.[1]' sail.out | cmp - actual
jq -s . sail.out c.out >pair
"$bin" witness pair >proof
# Original statement emitter and witness on the same synthetic trees.
shasum -a 256 -c - <<'HASHES'
e82df9b2fe85541b5ae4e87b3abe2dbafe5a6df3ae160aae57da8503c3337eba  sail.out
74715217f3462d22d1849791ee5d857e36285bd0f7d398e8ce92b0066cefa663  sail.render
eb573eb32de48011928c182be19d75c0ea6be84b684488c844ca9773953dd789  c.out
e5d0e556e06f45dcafc952ff3b2896359e7479b5da7b4455d4d2471a6205e8f3  c.render
e0a3c90ac07ae7308eec389e5b756169bf40ab1992403db1cfa46c345a7b7bbf  proof
HASHES
reject invalid pair
reject c sail
reject sail c
reject fall sail
reject render missing
for edit in '.[0][0][0]="bogus"' '.[0][1][1][2]=1' '.[0][1][2][1]=7' \
            '.[0][1][0][1][1]="unknown"' '.[0][1][3][1]="target"' \
            '.[0][1][3][2][2][0][1][1]="addr"' '.[0][1][5][1]="absent"'; do
    jq "$edit" sail >bad
    reject sail bad
done
for edit in '.[0][1][0][2]="other"' '.[0][1][0][1]="z_PC"' '.[0][1][1][3]=true' \
            '.[0][1][2][1][2]=[]' '.[0][1][2][1][2][0][1]="wrong"' \
            '.[0][1][3][1][2][0][1]="zghz311"' '.[0][1][4][1][2][1][1]="x"' \
            '.[0][1][6][2][1]="18446744073709551616"'; do
    jq "$edit" c >bad
    reject c bad
done
for edit in '.[0][0][0] += "\n#check"' '.[0][0][0]=".1"' '.[0][1]=[]' \
            '.[1][0]=[range(201)|".done"]' '.[1][1][0]="1"*1025' \
            '.[0][0]+=[.[0][0][0]]' '.[0][0][0] |= sub("read 0";"read 2")' \
            '.[1][0][6]=".put .pc (.read 2)"' '.[1][0][5]=".done"' \
            '.[1][1][0] |= sub("read 1";"read 0")'; do
    jq "$edit" pair >bad
    reject witness bad
done
echo 'Checked both translations, eight control declarations and 30 refusals.'
