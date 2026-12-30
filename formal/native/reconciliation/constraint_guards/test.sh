#!/bin/sh
# Exercise a complete synthetic choice inventory and its generated guards.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    reader=$work/target/debug/constraint_guards
else
    reader=$(CDPATH='' cd "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$work"

refuse() {
    if "$reader" "$@" > out 2> err; then
        echo "accepted changed input $*" >&2
        exit 1
    fi
    test ! -s out
    grep -q 'invalid constraint' err
}

# Include two keys that need special treatment, one key that keeps
# the fallback, and a separate key for the unguarded observations.
echo '["src/x.sail"]' > names
jq -nc '[range(79) | if .==0 then "Unpredictable_ALUEXCEPTIONRETURN"
    elif .==1 then "Unpredictable_LS64UNSUPPORTED"
    else "Unpredictable_K\(.)" end]' > keys
jq -nc '[range(29) | if .==0 then "Constraint_NONE"
    elif .==2 then "Constraint_UNDEF" elif .==4 then "Constraint_NOP"
    elif .==12 then "Constraint_FAULT" else "Constraint_V\(.)" end]' > values
jq -nc --slurpfile k keys '
    [range(288) | (if .<194 then .%9 elif .<277 then 9 else 10 end) as $i |
    [$k[0][$i],(if $i==10 then [] else
        [(if $i==1 then "Constraint_FAULT" elif $i==9 then "Constraint_NONE"
          else "Constraint_UNDEF" end),"Constraint_NOP"] end)]]' > sites
cat > source <<'SAIL'
function ConstrainUnpredictable which = {
    return(__UNKNOWN_Constraint())
}
function __UNKNOWN_Constraint () = undefined
SAIL
jq -r '.[] | if .[1]==[] then "match ConstrainUnpredictable(\(.[0]))"
    else "let c : Constraint = ConstrainUnpredictable(\(.[0]));",
         "assert(c == \(.[1]|join(" | c == ")));"
    end' sites >> source
"$reader" source names source > found
jq -c 'map(.[2:4])' found > got
cmp sites got
sed 's/ | c == / \& c == /' source > bad
refuse source names bad
"$reader" select sites > policy
jq -e 'length==9 and .Unpredictable_ALUEXCEPTIONRETURN=="Constraint_UNDEF" and
        .Unpredictable_LS64UNSUPPORTED=="Constraint_FAULT"' policy >/dev/null
jq '.[0][1]=["Constraint_NONE"]' sites > bad
refuse select bad

# Compare the policy patch, its reverse, and all bytes outside the edit.
cat > base <<'C'
head
  zcbz35791 = z__UNKNOWN_Constraint(UNIT);
tail
C
jq -nc --slurpfile p policy --argjson size "$(wc -c <base)" '[0,$size,$p[0]]' > edit
"$reader" edit edit base > edited
head -n 1 edited | jq -rj . > patch
test "$(shasum -a 256 patch | cut -d' ' -f1)" = 21dde9a9f9b4ee543cd9762ce0fecbce082d94fb4217886f6660f78735de360f
tail -n +2 edited > changed
jq -nc --slurpfile p policy --argjson size "$(wc -c <changed)" '[0,$size,$p[0]]' > recover
"$reader" recover recover changed base > got
cmp got base
sed 's/head/Head/' changed > bad
refuse recover recover bad base
cat base base > twice
refuse edit edit twice

# The source record retains its assertion width. The independent C
# example below has one short circuit and one final comparison.
jq -r '.[] | "zc = zConstrainUnpredictable(z\(.[2]));",
    if .[3]==[] then empty else
    "{ bool zx; { bool za; za = eq_zConstraint(zc, z\(.[3][0])); bool zb; if (za) { zb = true; } else { zb = eq_zConstraint(zc, z\(.[3][1])); } zx = zb; } unit zu; zu = sail_assert(zx, \"src/x.sail:\(.[1]).\(.[4]-2)-\(.[1]).\(.[4]-1)\");"
    end' found > code
sed -n '2p' code > guard
printf zc > variable
"$reader" guard variable guard > got
test "$(cat got)" = '["Constraint_UNDEF","Constraint_NOP"]'
for edit in 's/x.sail/x-1.sail/' 's/if (za)/if (zx)/' 's/ = true;/ = false;/' \
            's/eq_zConstraint(zc,/eq_zConstraint(zu,/' 's/sail_assert(zx,/sail_assert(true,/'; do
    sed "$edit" guard > bad
    refuse guard variable bad
done
jq -nc --argjson size "$(wc -c <code)" '[["helper",0,$size]]' > spans
printf 'zConstrainUnpredictable(\nzConstrainUnpredictable(\n' >> code
"$reader" scan found spans policy code > scan
jq -e '(.[0]|length)==277 and (.[1]|length)==11 and .[2]==194 and (.[3]|length)==4' scan >/dev/null
jq '.[0][4]+=1' found > bad
refuse scan bad spans policy code
jq '.[0][3]|=reverse' found > bad
refuse scan bad spans policy code
jq '.Unpredictable_K10="Constraint_NOP"' policy > bad
refuse scan found spans bad code
jq -nc --slurpfile k keys --slurpfile v values --slurpfile p policy --slurpfile s scan '
  [$s[0][0],($p[0]|to_entries|map([.key,.value])),$k[0],$v[0],$s[0][1]]' > rows
"$reader" render rows "$here/ConstraintRows.lean.in" > lean
test "$(shasum -a 256 lean | cut -d' ' -f1)" = 02b098ca0a9bdcf6a8ed269ee5b522e0c351a1c3e4776d3a3a395aea5653929d
jq '.[0][0][4][0]="Constraint_MISSING"' rows > bad
refuse render bad "$here/ConstraintRows.lean.in"
cat "$here/ALUExceptionReturn.sail" > alu
cat >> alu <<'SAIL'
function HaveAArch32EL(el) = (el == EL0)
let M32_User : bits(5) = 0b10000
let M32_System : bits(5) = 0b11111
SAIL
cat > modes <<'C'
zuser = UINT64_C(0b10000);
  zM32_User = zuser;
zsystem = UINT64_C(0b11111);
  zM32_System = zsystem;
static bool EQUAL(zConstraint)(enum zConstraint op1, enum zConstraint op2) {
  return op1 == op2;
}
C
echo '#define EQUAL(type) eq_ ## type' > header
printf 'unit sail_assert(bool b, const_sail_string msg)\n{\n  if (b) return UNIT;\n}\n' > assertion
cat > exits <<'JSON'
[[["Undefined","","src/v8_base.sail:42341.8-42341.32",0],["Undefined","","src/v8_base.sail:42347.14-42347.38",0]],
 ["zgsz319970 = zEndOfInstruction(UNIT);","zcbz33532 = zAArch32_ExceptionReturn(zaddress, zgaz322990);"]]
JSON
"$reader" assumptions exits alu modes header assertion "$here/ALUExceptionReturn.sail" > got
grep -qx checked got
sed 's/42347/42348/g' exits > bad
refuse assumptions bad alu modes header assertion "$here/ALUExceptionReturn.sail"
sed 's/zM32_User = zuser/zM32_User = zsystem/' modes > bad
refuse assumptions exits alu bad header assertion "$here/ALUExceptionReturn.sail"
refuse assumptions exits alu modes assertion header "$here/ALUExceptionReturn.sail"
echo "Checked 288 Sail uses, nine policy edits, 277 guards and eleven unchanged fallbacks"

# Use the same rows for the switch, archived rule file and proofs. These
# are synthetic inputs, with the issued identities for the build and ALU.
profile=$here/profile.json
claims=$here/claims.json
"$reader" rules found > got
cmp got policy
"$reader" manifest "$profile" found patch > manifest
head -n 1 manifest | cmp - policy
tail -n 1 manifest > report
jq -cS --arg patch "$(shasum -a 256 patch | cut -d' ' -f1)" \
    --arg rules "$(shasum -a 256 policy | cut -d' ' -f1)" '
    {parent,model,object,executable,runtime,
     files:{"constraints.patch":$patch,"rules.json":$rules}}' "$profile" > expected
cmp report expected
jq '.runtime={}' "$profile" > bad
refuse manifest bad found patch
jq '.[5]|=.[0:2]' found > bad
refuse manifest "$profile" bad patch
jq '.[3][3]=["Constraint_OTHER"]' found > bad
refuse rules bad

cat code modes > model
jq -nc --slurpfile k keys --slurpfile v values --slurpfile a "$claims" --slurpfile e exits \
    '[$k[0],$v[0],$a[0].alu,$e[0]]' > observations
set -- spans alu model header assertion "$here/ALUExceptionReturn.sail" "$here/ConstraintRows.lean.in"
"$reader" proof "$profile" "$claims" found observations "$@" > package
tail -n +2 package | cmp - lean
head -n 1 package | jq -c '.[0]|[.guards,.rules,.keys,.values,.unguarded]' | cmp - rows
head -n 1 package | jq -e --slurpfile s scan --slurpfile a "$claims" --slurpfile p "$profile" '
    .[1]=={policy:$p[0].report,alu:$a[0].alu,assertions:277,unguarded:11,
           oldFailures:194,rejected:$s[0][3]}' >/dev/null
for expr in '.[0] |= .[1:]' '.[1][2] = "Constraint_BAD"' \
        '.[1][4] = "Constraint_BAD"' '.[2] = "other"' '.[3][1] |= reverse'; do
    jq "$expr" observations > bad
    refuse proof "$profile" "$claims" found bad "$@"
done
jq '.controls=[]' "$claims" > bad
refuse proof "$profile" bad found observations "$@"
jq '.[1][1]=.[0][1]' found > bad
refuse proof "$profile" "$claims" bad observations "$@"
echo "Matched the policy manifest, proof tables and rendered Lean module."
