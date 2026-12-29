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
echo 'Matched 29 entry steps, 116 sites, 1,308 cases, 633 taken and both branch reports.'
