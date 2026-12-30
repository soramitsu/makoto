#!/bin/sh
# Decoder reader and scoped primitive checks with synthetic observations.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$dir/"
    "${KAMOTSU:-kamotsu}" --package "$dir" build >&2
    bin=$dir/target/debug/reader_checks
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

"$bin" references >refs
test "$(digest refs)" = 06b77632e6df71ca30d3c34d9acd12b8f153ea6c30e5a73aefb6f4f7b715d0a9
"$bin" primitive-plan >probes
test "$(digest probes)" = 950ef5e6e2fc38dee04b5e8693f8bdc62f7eb13179db478164c57ed3e41c5ec8
"$bin" reader-plan "$fixtures/inputs.json" >plan
test "$(digest plan)" = a8398438a1dfd70deb35bd3498aaf5efcc963df069706216852c78c9ca6876c7
for i in 0 1 2 3; do
    jq -jr ".[$i]" refs >"src$i"
done
"$bin" helper-edits src0 src1 src2 src3 >edits
test "$(digest edits)" = 633c75e7b3593ef616200e627bd6c79edab72809de95bd9d9489ecece613b6d2
jq -e 'map(.[0]) == [0,0,1,2,2,3] and
       ([.[1][1] | scan("goto end_block_exception_")] | length) == 2' edits >/dev/null
for i in 0 1 2 3; do
    mv "src$i" saved
    : >"src$i"
    reject 'missing helper edit' helper-edits src0 src1 src2 src3
    mv saved "src$i"
done
reject 'different control emission' nofold refs
if [ -n "${MAKOTO_NOFOLD_C:-}" ]; then
    "$bin" nofold "$MAKOTO_NOFOLD_C" >profile
    jq -e '.helpers == ["zZeros","zHaveFP16Ext"] and .cells == {"I":1214,"B":509}' profile >/dev/null
fi
impl=$fixtures/runtime.c
header=$fixtures/header.h
test "$("$bin" runtime "$impl" "$header")" = ok
sed 's/UNIT 0/UNIT 1/' "$header" >bad
reject 'changed runtime constants' runtime "$impl" bad
for edit in 's/(uint64_t) n/(uint64_t) n+1/' 's/mpz_get_ui(op)/mpz_get_ui(op)+1/'; do
    sed "$edit" "$impl" >bad
    reject 'changed runtime constants' runtime bad "$header"
done

"$bin" primitives "$fixtures/default.json"
scoped=$fixtures/scoped.json
"$bin" primitives "$scoped"
sed 's/false/true/' "$scoped" >bad
reject 'unexpected default primitive scope' primitives bad
sed 's/true,null/false,null/' "$scoped" >bad
reject 'synthetic primitive edit survived' primitives bad
sed 's/12/13/' "$scoped" >bad
reject 'unexpected primitive interpretation' primitives bad
sed 's/"dst":0/"src":0/' "$scoped" >bad
reject 'unexpected undefined_int interpretation' primitives bad
sed 's/true,true,false/true,true,true/' "$scoped" >bad
reject 'primitive scope leaked' primitives bad

observed=$fixtures/observations.json
"$bin" reader "$observed"
sed 's/18446744073709551612/4/' "$observed" >bad
reject 'changed decoder arguments' reader bad
for edit in 's/ambiguous/absent/' 's/declaration zgaz33220/other/' \
            's/different body sources//' 's/shadowed/wrong/'; do
    sed "$edit" "$observed" >bad
    reject 'unexpected decoder rejection' reader bad
done
sed 's/true,true,true/true,false,true/' "$observed" >bad
reject 'accepted invalid source file' reader bad
sed 's/null,null/[[0,""]],null/' "$observed" >bad
reject 'unexpected kernel verdict' reader bad
sed 's/null,null/null,[808,[],"shadowed"]/' "$observed" >bad
reject 'unexpected body archive' reader bad
