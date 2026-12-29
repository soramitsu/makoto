#!/bin/sh
# Check ordered decoder tables, Lean projections and control verdicts.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$dir/"
    "${KAMOTSU:-kamotsu}" --package "$dir" build >&2
    bin=$dir/target/debug/decoder_controls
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

"$bin" table BranchExcSys "$fixtures/table.json" >SailBranchExcSys.lean
cmp "$fixtures/SailBranchExcSys.lean" SailBranchExcSys.lean
test "$("$bin" ordered BranchExcSys "$fixtures/table.json")" = 2
reject 'unknown decoder group' table Unknown "$fixtures/table.json"
sed 's/\[60,0\]/[59,0]/' "$fixtures/table.json" >bad
reject 'different ordered decoder arguments' ordered BranchExcSys bad
# Render the disagreement intact so the kernel sees the altered input.
"$bin" table BranchExcSys bad >changed
grep -Fq '[(59, 0), (45, 5)]' changed
grep -Fq '[(0, 4), (5, 19)]' changed
printf '[]' >empty
reject 'expected two decoder tables' table BranchExcSys empty
reject 'incomplete C decoder context' edits empty
context=$fixtures/context.json
results=$fixtures/results.json
"$bin" edits "$context" >edits
test "$(digest edits)" = f1cd1bd9c4e5dec71367b461fb1effe096ff4a446cf4d546d3fa2179915ce408
"$bin" controls "$context" "$results"
sed 's/5761/5760/' "$results" >bad
reject 'different decoder argument count or branch binding' controls "$context" bad
sed 's/\[60,0\]/[60,1]/' "$results" >bad
reject 'different decoder argument count or branch binding' controls "$context" bad
for expected in 'accepted different row' 'Sail clause body 26' 'octal C decoder literal' 'extra predicate' 'inventory'; do
    sed "s/$expected/unexpected/" "$results" >bad
    reject 'unexpected decoder control verdict' controls "$context" bad
done
