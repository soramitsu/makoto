#!/bin/sh
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    checker=$tmp/target/debug/system_access
else
    checker=$(CDPATH='' cd "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$tmp"

reject() {
    if "$checker" "$@" >out 2>err || [ -s out ]; then
        echo "accepted $*" >&2
        exit 1
    fi
    grep -qx 'invalid system access' err
}

jq -c --rawfile gate "$here/gate.sail" -f "$here/fixture.jq" "$here/profile.json" > sample
for name in s c permission branch table; do jq -c ".$name" sample > "$name"; done
jq -jr .source sample > source
"$checker" inspect s c permission branch "$here/profile.json" "$here/gate.sail" > actual
printf '\n' >>actual
cmp table actual

# The earlier independent enumerator and theorem writer produced these digests.
"$checker" matrix source > matrix
head -n 1 matrix | jq -e '.=={"no":131040,"yes":29,"el0":1,"el3":1,"implementation":1}' > /dev/null
tail -c 1179640 matrix > binary
test "$(shasum -a 256 binary | cut -d' ' -f1)" = b2f31c9ed663c8d36c817f32a8c51c8b1b873071a63438dd17efab7c0457001f
"$checker" lean source "$here/SystemRows.lean.in" > rows
test "$(shasum -a 256 rows | cut -d' ' -f1)" = 8e2269c832b93f572fcae7691f67a61ddafb21846e7b4989d266081831851e68

for edit in 's/read @ op0/read @ op1/' 's/bitzero/bitthird/' 's/return(false)/return(true)/'; do
    sed "$edit" source > changed
    reject matrix changed
done
reject lean source source
for edit in '.s.CheckTransactionalSystemAccess|=sub("return\\(true\\)";"return(false)")' \
    '.c.CheckTransactionalSystemAccess|=sub("goto cleanup_0";"goto cleanup_5")' \
    '.c.CheckTransactionalSystemAccess|=sub("case_0, case_1";"case_1, case_0")' \
    '.permission[2][6][2][2][1]="zop1"' '.permission[2][11][2][2][2][2][0][1]="1"' \
    '.permission[2][13][2]+=1' '.permission[2][14][1]+=1' '.permission[2][17][1]-=1' \
    '.branch[2][1][2][1]="zHalted"' '.branch[2][11][2]+=1' '.branch[2][32][2][2][0][1]="0b01"' \
    '.s.AArch64_CheckSystemAccess|=sub("depth > 0";"depth >= 0")' \
    '.c.AArch64_ExecutingBTIInstr|=sub("64 - 10";"64 - 9")' \
    '.s.AArch64_SystemAccessTrapSyndrome|=sub("21 .. 20";"22 .. 20")' \
    '.c.AArch64_SystemAccessTrapSyndrome|=sub("INT64_C\\(21\\)";"INT64_C(22)")' \
    '.s.FailTransaction__1=""'; do
    jq -c "$edit" sample > changed
    for name in s c permission branch; do jq -c ".$name" changed > "$name"; done
    reject inspect s c permission branch "$here/profile.json" "$here/gate.sail"
done

cat > keys <<'KEYS'
["if x == \"k\" then { return(true) } else { assert(false) }","a = eq_string(zx, \"k\");\nif (a) goto then_1;\nconcat_str(...); sail_assert(false, \"src/impdefs.sail:694.20-694.21\")","zImpDefBool(zx)"]
KEYS
test "$("$checker" keys keys)" = 1
for edit in '.[0]|=sub("k";"")' '.[1]|=sub("if \\(a";"if (b")' '.[1]|=sub("694";"693")' '.[2]=""'; do
    jq -c "$edit" keys > changed
    reject keys changed
done

cat > model <<'MODEL'

struct zHCR_EL2_Type {uint64_t zbits;};
struct zHCR_EL2_Type zHCR_EL2;
bool zCheckTransactionalSystemAccess(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
MODEL
printf 'abi' > abi
printf 'reset\n' > reset
"$checker" driver model abi reset "$here/driver.c.in" > driver
{ printf 'abi\n'; cat reset "$here/driver.c.in"; } | cmp - driver
sed 's/zbits/field/' model > changed
reject driver changed abi reset "$here/driver.c.in"
echo 'Matched 32 system-access rules, all keys and 25 rejection controls.'
