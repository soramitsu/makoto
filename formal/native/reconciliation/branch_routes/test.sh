#!/bin/sh
# Exercise source extraction, symbolic address selection and event order
# without redistributing either Arm model or running generated source.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    bin=$work/target/debug/branch_routes
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$work"
cp "$here"/fixtures/* .
count=0
reject() {
    rc=0
    "$bin" "$@" >out 2>err || rc=$?
    test "$rc" = 1
    test ! -s out
    count=$((count+1))
}
cat >stubs <<'EOF'
// Synthetic stub
function Hint_Branch hint = {
    Branchtypetaken = hint;
}
EOF
cat >fetch <<'EOF'
if Branchtypetaken == BranchType_RESET then {
    CheckResetCatch();
    Branchtypetaken = BranchType_UNKNOWN
}
EOF
"$bin" manifest >manifest
grep -Fq '"BranchTo":[' manifest
reject old base.sail stubs fetch
reject new base.sail stubs fetch
"$bin" extract sail base.sail stubs fetch >parts
grep -Fq '"reset":"Branchtypetaken"' parts
"$bin" extract c headers.c.txt >c
grep -Fq '"reset":"BranchTaken"' c
sed 's/zBranchTaken =/zBranchtypetaken =/; /zHint_Branch(/,$ { /^{$/a\
  zBranchtypetaken = zhint;
}' headers.c.txt >candidate
"$bin" extract c candidate >parts
grep -Fq '"reset":"Branchtypetaken"' parts
cat stubs stubs >bad
reject extract sail base.sail bad fetch
sed 's/Branchtypetaken = BranchType_UNKNOWN/other = BranchType_UNKNOWN/' fetch >bad
reject extract sail base.sail stubs bad
cat base.sail fetch >bad
reject extract sail bad stubs fetch
sed 's/zCheckResetCatch(UNIT);/other();/' headers.c.txt >bad
reject extract c bad
sed 's/zBranchTaken =/xzBranchTaken =/' headers.c.txt >bad
reject extract c bad
printf '\nlog(zBranchtypetaken);\n' >>candidate
reject extract c candidate
reject profile c headers.c.txt
reject profile sail base.sail
cat >alias <<'EOF'
void zAddrTop(sail_int *zcbz3776, uint64_t zaddress, bool zIsInstr, uint64_t zel)
{ f((*(&zcbz3776)), (*(&zcbz3776)), (*(&zcbz3776))); }
EOF
test "$("$bin" body c AddrTop alias)" = '{ f(&zcbz3776, &zcbz3776, &zcbz3776); }'
sed 's/, (\*(\&zcbz3776))//g' alias >bad
reject body c AddrTop bad
reject body c BranchTo alias
printf 'function Hint_Branch hint = {}' >stub
test "$("$bin" body sail Hint_Branch stub)" = '{}'
printf '%s' '[[0,false,false,false,true],[3,true,false,true,false],[1,false,true,true,true]]' >cfg
test "$("$bin" tops cfg)" = '[63,55,31]'
sed 's/0,/4,/' cfg >bad
reject tops bad
sed 's/false/0/' cfg >bad
reject tops bad

cat >hint <<'EOF'
[["Hint_Branch",["h"],[
  ["assign","Branchtypetaken",["var","h"],false],
  ["return",["lit","0"]]
]]]
EOF
test "$("$bin" hint hint)" = '[["hint",130]]'
sed '/assign/d' hint >quiet
test "$("$bin" hint quiet)" = '[]'
sed 's/"var","h"/"var","missing"/' hint >bad
reject hint bad
reject hint programs.json

# Each group of eight configurations follows the same address rule.
slice='[63,64,false],[63,64,false],[55,56,false],[55,56,false]'
slice="$slice,[31,32,false],[31,32,false],[31,32,false],[31,32,false]"
pair="$slice,$slice"
printf '{"hint":true,"reset":true,"table":[%s,%s,%s,%s]}\n' "$pair" "$pair" "$pair" "$pair" >expected
"$bin" sail Branchtypetaken programs.json >result
cmp expected result
sed '/assign.*Branchtypetaken/d' programs.json >quiet
sed 's/true/false/g' expected >old
"$bin" sail BranchTaken quiet >result
cmp old result

reject generated Branchtypetaken programs.json
grep -Fq 'changed C locals' err
reject sail missing programs.json
reject sail BranchTaken hint
reject sail BranchTaken manifest
mutate() {
    sed "$1" programs.json >bad
    if cmp -s bad programs.json; then exit 1; fi
    reject sail Branchtypetaken bad
}
mutate 's/"55"/"56"/'
mutate 's/"__BranchTaken"/"_PC"/'
mutate 's/"_PC",\["var","y"/"_PC",["var","x"/'
mutate 's/"BranchType_RESET"/"BranchType_DIR"/'
mutate 's/"Hint_Branch"/"BranchTo"/'
mutate 's/"call","Hint_Branch"/"call","HaveBRBExt"/'
mutate 's/"call","UsingAArch32"/"call","HaveBRBExt"/'
mutate 's/"call","AArch64_BranchAddr"/"call","BranchTo"/'
mutate 's/"lit","64"/"lit","32"/'
mutate 's/"lit","0"\]\],\["lit","64"/"lit","1"]],["lit","64"/'
mutate 's/,7\],/,0],/'
mutate 's/,7\],/,130],/'
mutate '/SPEBranch.*false/s/false/true/'
mutate '/BRBEBranch/d'
mutate '/sail_branch_announce/d'
mutate '/assign.*__BranchTaken/d'
printf 'Checked both reset destinations, 64 configurations with and without hints and %s refusals.\n' "$count"
