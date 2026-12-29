#!/bin/sh
# Synthetic stopped and repaired traces from 17 A32 and six T32 inputs.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$dir/"
    "${KAMOTSU:-kamotsu}" --package "$dir" build >&2
    bin=$dir/target/debug/pending_faults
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

anchors=$fixtures/anchors.json
source=$fixtures/dispatch.c
"$bin" mark "$source" "$anchors" >marked.c
test "$(digest marked.c)" = 44d267917f3e3f2de59a2368ba0b500970178df2e0498b0b0043cf244f204cec
: >bad
reject 'wrong unmatched exit site' mark bad "$anchors"
cat "$source" "$source" >bad
reject 'wrong unmatched exit site' mark bad "$anchors"
for edit in 's/true/false/' '/unit zgsz3250223/,$d' 's/zgsz3250207/UNIT/'; do
    sed "$edit" "$source" >bad
    reject 'wrong unmatched exit site' mark bad "$anchors"
done

for input in cases traces exits original; do
    gzip -dc "$fixtures/$input.json.gz" >"$input"
done
"$bin" render cases >PendingCases.lean
test "$(digest PendingCases.lean)" = 7694ff8819cb9f181f91234f54c570e306222ea474d91fea4675bbaf903ec8dc
printf null >absent
test "$("$bin" compare cases traces absent original)" = 23
test "$("$bin" compare cases traces exits original)" = 23
"$bin" challenge cases traces exits original
sed 's/escaped constrained/other constrained/' exits >bad
reject 'different throw after repair' compare cases traces bad original
sed 's/18446744073709551615/18446744073709551614/' original >bad
reject 'wrong pre-fault history' compare cases traces exits bad
sed 's/18446744073709551615/+0018446744073709551615/g' traces >padded
test "$("$bin" compare cases padded absent original)" = 23
