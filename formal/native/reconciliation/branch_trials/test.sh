#!/bin/sh
# Synthetic trace and cases. Fixed digests were measured independently.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$dir/"
    "${KAMOTSU:-kamotsu}" --package "$dir" build >&2
    bin=$dir/target/debug/branch_trials
else
    bin=$(CDPATH="" cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$dir"

reject() {
    rc=0
    "$bin" "$@" >out 2>err || rc=$?
    test "$rc" = 1
    test ! -s out
    test "$(cat err)" = 'invalid branch probe inputs'
}

digest() {
    if command -v sha256sum >/dev/null; then sha256sum "$1" | cut -c1-64
    else shasum -a 256 "$1" | cut -c1-64
    fi
}

req=$here/fixtures/requests.json
piece=$here/fixtures/prefix.lean.in
test "$(digest "$here/probe.c")" = 78c597a07a5324ecc14721396f0b788767d17a19b97d8e999b0b8558ac59ff2b
"$bin" scenarios "$req" >rows
test "$(digest rows)" = af3aa125bb2c8d01e3ce7a5ca0df6cd8c0fa7282668e2355c69afa1e88c65d79
"$bin" entry "$req" "$piece" >prefix.bin
test "$(digest prefix.bin)" = 78e6e39edabd4f13ba42fd11d28e1478e74d9466ba357fec2736f4ad6b9e1ebe
"$bin" requests "$req" "$piece" >packet
test "$(digest packet)" = f8ac946931cf54a6e4c9358c27e4eb19296f123e6b8758ecf3be8ede281d49a8
for edit in 's/def header/def missing/' 's/0x0]/0x1]/' 's/d503201f/d503201e/' \
            's/1001849a0/1001849a4/' '/  (28,/d'; do
    sed "$edit" "$piece" >bad
    reject entry "$req" bad
done
for edit in '/4296589428,/d' 's/4296589428/4296589432/' 's/\[8,8\]/[9,8]/' \
            's/\[8,8\]/[4,8]/' 's/\[2,1,32,8,/[2,0,32,8,/' 's/130,0,30/130,0,31/'; do
    sed "$edit" "$req" >bad
    reject requests bad "$piece"
done
printf '%s\n' 'enum zBranchType { CALL, RET };' >kind
printf '%s\n' 'unit zcbz314548;' '  zcbz314548 = UNIT;' 'zBranchTaken = zBranchType_UNKNOWN;' >writes
cat kind writes >model
"$bin" enum model >actual
cmp kind actual
"$bin" aligned model >actual
sed -e '/^  zcbz314548 = UNIT;$/a\
  zBranchtypetaken = zhint;
' -e 's/zBranchTaken =/zBranchtypetaken =/' model >expected
cmp expected actual
cat model model >bad
reject enum bad
reject aligned bad
reject enum writes
reject aligned kind

printf '%s\n' '{"cases":1308,"different":633,"initial":0,"prefix_kind":0,"prefix_mask":268435519,"reset":true,"taken":633}' >baseline
printf '%s\n' '{"cases":1308,"different":0,"initial":9,"prefix_kind":5,"prefix_mask":0,"reset":true,"taken":633}' >recent
test "$("$bin" snapshot baseline)" = ok
test "$("$bin" current recent)" = ok
reject snapshot recent
reject current baseline
sed 's/268435519/0/' baseline >bad
reject snapshot bad
sed 's/true/false/' recent >bad
reject current bad

# The profile probe checks three helpers on four 64-bit control words.
for reg in BRBFCR_EL1 MDCR_EL3 PMBLIMITR_EL1 PMSIDR_EL1; do
    echo "struct z${reg}_Type {uint64_t zbits;};"
done >regs
cat regs kind >types
"$bin" profile-header types >actual
cmp kind actual
cat regs types >bad
reject profile-header bad
sed 's/MDCR_EL3/MDCR_EL2/' types >bad
reject profile-header bad
reject profile-runtime types

echo '{"BRBFCR_EL1":0,"MDCR_EL3":268435456,"PMBLIMITR_EL1":0,"PMSIDR_EL1":16998479,"cases":[320,768,768],"changes":[160,192,192]}' >profile
"$bin" observed-snapshot profile >actual
cmp profile actual
sed 's/16998479/18446744073709551615/' profile >new
"$bin" observed-current new >actual
cmp new actual
reject observed-snapshot new
for edit in 's/EL1":0/EL1":128/' 's/268435456/4294967296/' 's/268435456/8589934592/' \
            's/LIMITR_EL1":0/LIMITR_EL1":1/' 's/16998479/18446744073709551616/' \
            's/16998479/-1/' 's/16998479/false/' 's/320/321/' 's/192/192.0/' \
            's/"cases"/"changes"/' 's/160/159/' 's/{/{"extra":0,/'; do
    sed "$edit" profile >bad
    reject observed-current bad
done
echo '{"model":"pinned","sources":{"kind.h":"header"}}' >inputs
jq --slurpfile profile profile '.+{observed:$profile[0],trusted_object:false,object:("a"*64)}' inputs >report
test "$("$bin" profile-snapshot inputs report)" = ok
test "$("$bin" profile-current inputs report)" = ok
for patch in '.model="other"' '.extra=null' '.sources={}' '.trusted_object=1' '.object=("A"*64)' \
             '.object=("a"*63)' '.observed.changes[0]=159' 'del(.observed)' ; do
    jq "$patch" report >bad
    reject profile-current inputs bad
done
sed 's/"kind.h":/"kind.h":"header","kind.h":/' report >bad
reject profile-current inputs bad
echo 'Matched 29 entry steps, 116 sites, 1,308 cases, 633 taken and both guard profiles.'
