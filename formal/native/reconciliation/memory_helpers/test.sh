#!/bin/sh
# Synthetic trees exercise the same entry points as the live reader.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    bin=$tmp/target/debug/memory_helpers
else
    bin=$(CDPATH='' cd "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$tmp"
fixtures=$here/fixtures
offsets=$fixtures/offsets.json
alignment=$fixtures/alignment.json
reject() {
    reason=$1
    shift
    status=0
    "$bin" "$@" >out 2>err || status=$?
    test "$status" = 1
    test ! -s out
    test "$(cat err)" = "$reason"
}
mutate() {
    input=$fixtures/$1.json
    sed "$3" "$input" >bad
    if cmp -s bad "$input"; then echo "missing mutation $3" >&2; exit 1; fi
    reject "$2" "$1" bad
}
"$bin" offsets "$offsets" >rows
cmp rows "$fixtures/expected.lean"
"$bin" alignment "$alignment" >count
test "$(cat count)" = 288
# Keep variable identity independent of the generator's choice of names.
sed 's/zghz3/zghz103/g' "$offsets" >renamed
"$bin" offsets renamed >out
cmp rows out
reject 'changed base helpers' sources "$offsets" "$offsets" "$offsets"
kind='wrong extension type'
shift_error='wrong UXTX displacement'
aligned='wrong alignment predicate IsAligned__1'
last='wrong alignment predicate AllInAlignedQuantity'
mutate offsets "$kind" 's/0b011/0b101/'
mutate offsets "$kind" 's/"zExtendType_UXTX"/"zExtendType_SXTX"/'
mutate offsets "$kind" 's/"return","("/"throw","("/'
mutate offsets "$shift_error" 's/"var","reg"/"var","scale"/'
mutate offsets "$shift_error" 's/"var","i"/"lit","0"/'
mutate offsets "$shift_error" 's/"lit","64"/"lit","32"/'
mutate offsets "$shift_error" 's/"append_ss"/"unknown"/'
mutate offsets "$shift_error" 's/"var","zghz3"\],\["var","zghz4"/"var","zghz4"],["var","zghz3"/'
mutate offsets "$shift_error" 's/"var","shift"/"lit","0"/g'
mutate offsets "$shift_error" 's/"zero_extend"/"sign_extend"/'
mutate offsets "$shift_error" 's/"var","ok"/"var","false"/'
mutate offsets "$shift_error" 's/"ref","zghz4"/"ref","undeclared"/'
mutate alignment 'wrong zero extension helper' 's/"sail_zeros"/"undefined"/'
mutate alignment 'wrong zero extension helper' 's/"var","count"/"lit","0"/'
mutate alignment "$aligned" '/^\["IsAligned__1"/s/"var","w"/"lit","1"/'
mutate alignment "$aligned" 's/"mult_int"/"sub_int"/'
mutate alignment "$aligned" 's/"var","lo"/"lit","2"/'
mutate alignment "$aligned" 's/"jump",4/"jump",0/'
mutate alignment "$aligned" 's/"tdiv_int"/"bad"/1'
mutate alignment "$aligned" 's/"tdiv_int"/"bad"/2'
mutate alignment "$last" 's/"sub_bits_int"/"add_bits_int"/'
mutate alignment "$last" 's/"lit","1"/"lit","0"/'
echo 'Verified 128 offset rows, 288 alignment cases, a variable rename and 23 refusals.'
