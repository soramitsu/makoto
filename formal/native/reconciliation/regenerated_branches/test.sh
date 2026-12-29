#!/bin/sh
# Check the branch projection, restarts and changed observation verdicts.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$dir/"
    "${KAMOTSU:-kamotsu}" --package "$dir" build >&2
    bin=$dir/target/debug/regenerated_branches
else
    bin=$(CDPATH="" cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
fixtures=$here/fixtures
cd "$dir"
reject() {
    reason=$1
    shift
    rc=0
    "$bin" "$@" >out 2>err || rc=$?
    test "$rc" = 1
    test ! -s out
    test "$(cat err)" = "$reason"
}

digest() {
    if command -v sha256sum >/dev/null; then sha256sum "$1" | cut -c1-64
    else shasum -a 256 "$1" | cut -c1-64
    fi
}

"$bin" stimuli >stimuli.json
test "$(digest stimuli.json)" = b1035ac09c6efb3f5d1bb25c39a721c564de54cb3211ab323321ff68aa8bff50
"$bin" controls "$fixtures/observed.json"
sed 's/ambiguous/accepted/' "$fixtures/observed.json" >bad
reject 'unexpected branch control verdict' controls bad
sed 's/"DIRCALL":1/"DIRCALL":0/' "$fixtures/observed.json" >bad
reject 'wrong branch or packet observations' controls bad
reject 'unsupported mode' cases partial
test "$("$bin" cases callers)" = '[0,2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32]'
test "$("$bin" cases continuous)" = "$("$bin" cases segments)"
printf '\377\377\377\027\004\000\000\000\101\000\000\264\000\000\000\000' >transfers
printf '\101\000\000\067\000\000\000\000\000\004\000\221\010\000\000\000' >>transfers
test "$("$bin" actions transfers)" = '[[1,0],[null,8],[null,8],null]'
printf '\040\000\000\124\000\000\000\000' >bad
reject 'ambiguous conditional successor' actions bad
printf '\000\000\037\326\000\000\000\000' >bad
reject 'unsupported transfer' actions bad

# One call, a conditional fallthrough, a direct branch and a return.
printf '\001\000\000\224\100\000\000\124\001\000\000\024\300\003\137\326' >image
printf '\000\000\000\000\004\000\000\000\010\000\000\000\014\000\000\000' >pcs
printf '\000\000\000\100\003\000\000\000' >stop
"$bin" samples image stop pcs >actual
printf '{"DIRCALL":1,"DIR":1,"RET":1}\n\010\010\000\010\010\013\010\000\011\012' >expected
cmp expected actual
printf '\000\000\000\000\010\000\000\000' >bad
reject 'different immediate target' samples image stop bad
printf '\004\000\000\000' >bad
reject 'different fallthrough' samples image stop bad
printf '\000\000' >bad
reject 'truncated PC record' samples image stop bad

for size in 3 1 3 4 3; do
    printf '%b\000\000\000\000\000\000\000' "\\000$size"
done >lengths
printf '\013\004\010\013\013\004\004\013\004\012\002\013\004\011' >parts
"$bin" stitch lengths parts >actual
printf '[0,0,2,1,1]\n\013\004\010\000\000\000\012\002\002\011' >expected
cmp expected actual
printf '\010' | dd of=parts bs=1 seek=3 conv=notrunc 2>/dev/null
reject 'wrong restart byte' stitch lengths parts

# The reference compared the two profiles at every cut. The second
# regenerated piece must carry a direct jump across its first fallthrough.
printf '\004\000\000\000\000\000\000\000\003\000\000\000\000\000\000\000' >sizes
printf '\010\010\000\010\010\000\010' >prior
printf '\010\010\000\010\000\010' >snapshot
printf '\013\010\000\011\013\004\012' >pieces
printf '\013\010\000\011\001\012' >live
"$bin" aligned snapshot sizes prior snapshot >out
test "$(digest out)" = 4d1bbe4486585939574f8c84d05877c36e0a6e0a9587bb1e576313b781f828db
"$bin" aligned regenerated sizes pieces live >out
test "$(digest out)" = 5ea68563ac6b505755acf57d5bb47b3f86cfa250f7a40b172fe8b7a3cacf0876
test "$("$bin" difference snapshot live)" = 4
reject 'different branch flags' difference prior live
printf '\030\010\000\010\000\010' >bad
reject 'different branch flags' difference snapshot bad
reject 'wrong process opening' aligned snapshot sizes pieces live
reject 'continuous and segmented branch samples disagree' aligned regenerated sizes pieces snapshot
printf '\002\000\000\000\000\000\000\000' >two
printf '\013\017' >bad
reject 'unrecognized branch kind' aligned regenerated two bad bad
mkdir -p run/0 run/32
printf '\013\010\000\011' >run/0/branches.bin
printf '\013\004\012' >run/32/branches.bin
cat >rows <<'ROWS'
{"uninterrupted":false,"observations":[
  {"segments":[0],"steps":3,"branch_sha256":"c38550f63e5e0ee413fe05cb9de801d21d3328028fd9267c8967057092e052e0"},
  {"segments":[32],"steps":2,"branch_sha256":"4698e2734f62fc4c0fc3e13e9dd20a5e9e06293342da0a854fe004531e125c41"}]}
ROWS
"$bin" recordings run rows | cmp - pieces
printf '\013\004\010' >run/32/branches.bin
reject 'different input branches.bin' recordings run rows
mv run/0/branches.bin captured
ln -s ../../captured run/0/branches.bin
reject 'invalid input branches.bin' recordings run rows

cp "$fixtures/snapshot-build.json" build.json
jq '{model_sha256: .inputs["armv9.c"], profile:"snapshot", runtime_sources:
    (.inputs | del(.["armv9.c","arm_snapshot.h","kind.h","vector_sail.c","regenerated_run.h","step_stream.h","vector_trace.h"]))}' build.json >row
jq '.inputs | with_entries(select(.key | IN("vector_sail.c","regenerated_run.h","step_stream.h","vector_trace.h")))' build.json >observer
"$bin" provenance . row observer >out
jq -cS . out >canonical
jq -cS . build.json | cmp - canonical
printf ' ' >>build.json
reject 'wrong build record' provenance . row observer
sed 's/"armv9.c": "./"armv9.c": "0/' "$fixtures/snapshot-build.json" >build.json
reject 'different model' provenance . row observer
sed 's/"rts.c": "./"rts.c": "0/' "$fixtures/snapshot-build.json" >build.json
reject 'different runtime rts.c' provenance . row observer
printf '[]' >empty
reject 'expected four replay reports and three source inputs' compare . --out report empty
test ! -e report
echo 'Checked both splices, flags, branch file snapshots and build provenance.'
