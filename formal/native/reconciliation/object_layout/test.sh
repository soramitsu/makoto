#!/bin/sh
# Check the native object contract without assuming a local solver.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    bin="$tmp/object_layout"
    sh "$here/../../toolchain.sh" "${MAKOTO_DRIVER:?set MAKOTO_DRIVER to the self-hosted package driver}" "$here" "$bin"
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
digest() {
    if command -v sha256sum >/dev/null; then sha256sum "$1" | cut -c1-64
    else shasum -a 256 "$1" | cut -c1-64
    fi
}
refuse() {
    code=0
    "$bin" "$@" >partial 2>reason || code=$?
    test "$code" = 1
    test ! -s partial
}
cd "$tmp"
printf '[15,65535]' >counts
test "$("$bin" layout counts)" = '[912,816,16975]'
printf '[[0,65535]]' >short
refuse ranges short
grep -Fxq 'call ranges' reason
printf '[[4294967296,544,[1,8,8,8,8,8,8,1]],false,[]]' >fixed
jq '.[1]=true' fixed >slid
gzip -dc "$here/fixtures/transfers.gz" >caller
jq '.[1].caller.calls' caller >calls
test "$("$bin" ranges calls)" = true

# One placement witness, twelve hulls, then 23 or 33 separation tests.
# The sliding image also has one test for the counter and resolver.
check() {
    "$bin" queries "$1" >queries.json
    test "$(digest queries.json)" = "$3"
    jq -e --argjson n "$2" '.[2]|length==$n' queries.json >/dev/null
    jq -c '["sat"]+[range(1;.[2]|length)|"unsat"]' queries.json >answers
    "$bin" report "$1" answers >result.json
    test "$(digest result.json)" = "$4"
    for change in '.[0]="unsat"' '.[2]="sat"' '.[13]="unknown"' '.[-1]="sat"' \
                  'del(.[1])' '.+=["unsat"]'; do
        jq "$change" answers >bad
        refuse report "$1" bad
    done
}
check slid 47 4ca0b94e2f4f3d26df2c429d200bb682dc433b13f89934e7e8defc6cf89ed718 \
    db19c1881d7341cdff32efdbb81a4f872a3f20d2868a6b50263b648c4e78e18e
check caller 36 1c669d00ab759c626def80b712aee0098bc86902cb20dd6c9818587ecdb0da0f \
    71176326b3cdd212af8e2827720121f8f09bac7d27e9aadad83a2f4897dfac5a
check fixed 36 e6b727a4cf3b50ea786b99815d105f0065cc2b2fc71adb0b927af9b26b3499b3 \
    c9b611a4e373166ef3a4f80155ab68147b043814259e861f6c92b03126cbfa52
jq '.[2]=[["column1",8000000,8000001,false]]' fixed >outside
"$bin" queries outside >queries.json
test "$(digest queries.json)" = e12538f656113083db0ebf41dd0d8256cffc6b9d89e8309a0de8584dfd941968
jq '.[6]="sat"' answers >counterexample
refuse report outside counterexample
grep -Fxq 'wrapped or out-of-range byte' reason
jq '.[2]=[["image",396496,396504,true]]' slid >bad
refuse queries bad
grep -Fxq 'read-only destination' reason

# These are changes to the input observations, independent of the solver.
jq -c '
    (del(.[1].batch.accesses[-1])), (del(.[1].caller.accesses[-1])),
    (.[1].caller.calls[15][1]=1000001),
    (.[1].caller.accesses[8][0]="other"), (.[1].caller.accesses[8][5]=0),
    (.[1].caller.accesses[8][3]=336), (.[1].caller.accesses[8][3]=1),
    (.[1].caller.accesses[49][3]=8), (.[1].caller.accesses[128][5]=false),
    (.[1].caller.accesses[128][3]=96), (.[1].caller.accesses[0][3]=0),
    (.[1].caller.accesses[0][5]=true),
    (.[1].caller.accesses[128][3]=.[1].caller.accesses[129][3]),
    (.[1].caller.accesses[128]=["closure",64,"stack",200,8,true]),
    (.[1].batch.accesses[9][1]="store"), (.[1].batch.accesses[9][2]=8),
    (.[1].batch.accesses[10][2]=144), (.[1].batch.accesses[11][2]=256),
    (.[1].batch.accesses[12][2]=-552), (.[1].batch.accesses[12][2]=-15),
    (.[1].batch.accesses[0][3]=8), (.[1].batch.accesses[1][3]=1),
    (.[1].batch.accesses[8][2]=242), (.[1].batch.accesses[8][1]="column7"),
    (.[1].batch.accesses[8][3]=0), (.[1].batch.accesses[3][1]="column1"),
    (.[1].batch.accesses[1][2]="other"), (.[1].batch.accesses[13][0]=15),
    (.[1].batch.accesses[14][1]="store"), (.[2]="other"),
    (.[0][0]=0), (.[0][1]=545), (.[0][2][7]=8),
    (range(0;.[3]|length;7) as $i | .[3][$i][2] |= not)
' caller >mutations
n=0
while IFS= read -r data; do
    printf '%s' "$data" >bad
    refuse queries bad
    n=$((n+1))
done <mutations
test "$n" = 84
echo 'Checked fixed and sliding layouts, transfer inventories and 84 altered inputs.'
