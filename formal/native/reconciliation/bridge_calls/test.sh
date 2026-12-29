#!/bin/sh
# Compare the two transcript models and retained reference digests.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$dir/"
    "${KAMOTSU:-kamotsu}" --package "$dir" build >&2
    bin=$dir/target/debug/bridge_calls
else
    bin=$1
fi
digest() {
    if command -v sha256sum >/dev/null; then sha256sum "$1" | cut -c1-64
    else shasum -a 256 "$1" | cut -c1-64
    fi
}

reject() {
    reason=$1
    shift
    if "$bin" "$@" >"$dir/out" 2>"$dir/error"; then
        echo "accepted a change to $reason" >&2
        exit 1
    fi
    grep -Fxq "$reason" "$dir/error"
    test ! -s "$dir/out"
}

# The standalone report contains case data. Archive verification also
# checks the identities of the build inputs and the instruction spans.
"$bin" inputs >"$dir/in"
"$bin" outputs >"$dir/expected"
"$bin" report >"$dir/report"
test "$(digest "$dir/in")" = 8e5eee5dac56b25f6bfa6461dc53a5566d212df48b282058c8a3cc7955fe0942
test "$(digest "$dir/expected")" = 8bc47e98256c97971efdbb88b8d9a8d5d7a3d2fd56c22962c1ae8cb46186c45e
test "$(digest "$dir/report")" = 6f7fa1070b6cafbe6290b727c3982ddaa1b005937e244ddec76188005478d3c3
"$bin" lines "$dir/report" >"$dir/actual"
cmp "$dir/expected" "$dir/actual"
test "$("$bin" audit "$dir/report")" = '{"calls":352,"ledger_words":4224,"case_edits":1320}'
test "$("$bin" controls "$dir/report" "$dir/report")" = \
    '["all_calls","cases","outcomes_by_code","reserved_bytes","retries","splits","stdin_sha256","stdout_sha256","tail_bytes"]'

# The last ledger edit exercises a full 128-bit field, before checking
# transcript digests or outer metadata.
sed 's/"accepted": 3,/"accepted": 4,/' "$dir/report" >"$dir/bad"
reject "wrong accepted range" audit "$dir/bad"
sed 's/"reserved_bytes": 675,/"reserved_bytes": 674,/' "$dir/report" >"$dir/bad"
reject "changed storage extent" audit "$dir/bad"
sed 's/340282366920938463463374607431768211455/340282366920938463463374607431768211454/' "$dir/report" >"$dir/bad"
reject "wrong final ledger" audit "$dir/bad"
sed 's/"calls": 352,/"calls": 351,/' "$dir/report" >"$dir/bad"
reject "different totals" audit "$dir/bad"
sed 's/8bc47e98/9bc47e98/' "$dir/report" >"$dir/bad"
reject "different native transcript" audit "$dir/bad"
cp "$dir/report" "$dir/bad"
printf ' ' >>"$dir/bad"
reject "changed bridge report" controls "$dir/report" "$dir/bad"
echo 'bridge calls: 165 cases, 352 calls, 4224 ledger words and 1320 rejected edits passed'
