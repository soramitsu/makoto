#!/bin/sh
# Compare recording handlers, trial streams and the independent response reference.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$dir/"
    "${KAMOTSU:-kamotsu}" --package "$dir" build >&2
    bin=$dir/target/debug/dispatch_trials
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi

expect() {
    hash=$1
    shift
    "$bin" "$@" >out
    if command -v sha256sum >/dev/null; then actual=$(sha256sum out | cut -c1-64)
    else actual=$(shasum -a 256 out | cut -c1-64)
    fi
    test "$actual" = "$hash"
}

reject() {
    if "$bin" "$@" >out 2>err; then exit 1; fi
    test ! -s out
    test "$(cat err)" = 'invalid dispatch trial input'
}

cd "$dir"
cp "$here/fixtures/"* .
expect b63d07b47a85d1379e8e2cfd521b94df4590e804946c2ba90b363e5523768b43 harness tables.json model.c regions.c
expect e890a5a202e393cee972087b4cc94e067e1deac5508cdbcac508caf30601118d expected source.json checked.json
printf '%s' '[[16,[[12,4,13]]],[32,[[0,0,42]]]]' >sets
test "$("$bin" masks sets)" = '[[61440,53248],[4294967295,42]]'
printf '%s' '[[16,[[15,2,2]]]]' >sets
reject masks sets
printf '%s' '[[32,[[0,1,2]]]]' >sets
reject masks sets

sed 's/exception/missing/' model.c >wrong
reject harness tables.json wrong regions.c
sed 's/zdecode_test_1/bad name/' tables.json >wrong
reject harness wrong model.c regions.c
for change in 's/"tag":1/"tag":8/' 's/"A64_last"\]\]/"A64_unknown"]]/' \
              's/\[31,0\]/[32,0]/' 's/\[31,0\]/[31,2]/' 's/\[8,4\]/[8,9]/' \
              's/\[16,4,15\]/[16,4,16]/' 's/"T16"/"lost"/' 's/"miss-T32"/null/'; do
    sed "$change" source.json >wrong
    reject expected wrong checked.json
done
printf '%s' '[3940]' >wrong
reject expected source.json wrong
printf '%s' '{"sail.c":"d5770a018f6fe7b4dae2eea68c1bbd807b1f3176009d91df33adc9f442bacb52"}' >lib
test "$("$bin" runtime lib)" = ok
sed 's/d577/d578/' lib >wrong
reject runtime wrong
printf '%s\n' '3 0 5 0' >request
printf '%s\n' 'U miss-T16 5' >response
test "$("$bin" check response response)" = ok
reject check response request
printf '%s' 'U miss-T16 5' >wrong
reject check response wrong
echo 'Verified the C recording harness and 69,760 synthetic dispatch trials.'
