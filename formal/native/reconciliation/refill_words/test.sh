#!/bin/sh
# Check the pinned generator inputs, the archived sample and all report guards.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    bin=$dir/refill_words
    sh "$here/../receipt_build.sh" refill_words "$bin"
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

machine=$here/machine.json
generator=$here/../refill_probe.mkt
report=$here/report.json
"$bin" inputs "$machine" "$generator" >"$dir/input"
test "$(digest "$dir/input")" = 3a75f45f04fb114feade641f7daeceed84072340ea32319eb2bdd264a6eba5a2
"$bin" edits "$dir/input" >"$dir/edits"
test "$(digest "$dir/edits")" = c68451ffb4e2cd0b42d30a09e01bdb4198f4578514c7c655c90d3d57f5ee31df
mkdir "$dir/changes"
"$bin" stage-edits "$dir/input" "$dir/changes" >"$dir/jobs"
test "$(wc -l <"$dir/jobs")" -eq 25
printf 'panic at slot at row 0\n' >"$dir/log"
test "$("$bin" diagnostic "$dir/log" "$dir/changes/0.reason")" = true
if "$bin" push-diagnostic "$dir/log" "$dir/changes/0.reason"; then exit 1; fi
sed 's/3533415350/3533415351/' "$machine" >"$dir/bad"
reject "changed generator input" inputs "$dir/bad" "$generator"
reject "changed local generator interpreter" inputs "$machine" "$dir/bad"

# This is the pinned interpreter's 64-row --sample output. The standalone
# test decodes it without executing any binary supplied by an archive.
base64 -d <"$here/sample.gz.b64" | gzip -dc >"$dir/sample"
test "$(digest "$dir/sample")" = 5a048d3bbc92d98de4dfd33111778eb79f947bda2fb16e66cd73314756e668b5
"$bin" sample "$dir/sample" >"$dir/result"
test "$(digest "$dir/result")" = e91f67a5d20960371562f172ee28091c6fdf882ac96f868c5cc5c62fa5dd8845
cp "$dir/sample" "$dir/bad"
printf '\000' | dd of="$dir/bad" bs=1 seek=24192 conv=notrunc 2>/dev/null
reject "unexpected instructions visited" sample "$dir/bad"
printf '\000' >>"$dir/bad"
reject "unexpected sample length" sample "$dir/bad"
reject "short generator trace" trace "$dir/sample"

# Reuse the common logical fields to check the comparator in isolation.
test "$("$bin" check "$report")" = true
"$bin" controls "$report" >"$dir/controls"
test "$(digest "$dir/controls")" = 96e99970a2e35937b8b2576d1c3c744a85d163f00abed9ba5538fdbe4e772cc8
"$bin" cross "$report" "$report" "$report" >"$dir/cross"
cmp "$dir/controls" "$dir/cross"
test "$("$bin" cross-controls "$report" "$report" "$report")" = 11
sed 's/"rows": 1000000/"rows": 1000001/' "$report" >"$dir/bad"
reject "changed generator observations" check "$dir/bad"
reject "reconciliation seeded rows changed" cross "$report" "$dir/bad" "$report"
sed 's/"live_bytes": 50000000/"live_bytes": 50000001/' "$report" >"$dir/bad"
reject "reconciliation bounded live_bytes changed" cross "$report" "$report" "$dir/bad"
echo 'refill: 25 image edits, 64-row archived sample, 18 report edits and 11 comparisons passed'

push=$here/push.json
source_file=$here/../push_probe.mkt
"$bin" push-inputs "$machine" "$source_file" >"$dir/input"
test "$(digest "$dir/input")" = fa5563c8856877fa0a17eb9dcb5336cff50a92a49a44c4955b8a2419d1c8204f
"$bin" push-edits "$dir/input" >"$dir/edits"
test "$(digest "$dir/edits")" = a7f4679ac0efbc59c5087185b49c4e242deabe73eb87a03818f539713952a392
"$bin" push-images "$machine" >"$dir/images"
test "$(digest "$dir/images")" = 8b2db11d3da8158b1ae9624583a89da8dda5f1f1a5b67d1e4bd842205191d91a
sed 's/4294995996/4294995992/' "$machine" >"$dir/bad"
reject "invalid push input" push-inputs "$dir/bad" "$source_file"
reject "changed local push interpreter" push-inputs "$machine" "$generator"
base64 -d <"$here/synthetic.gz.b64" | gzip -dc >"$dir/sample"
test "$(digest "$dir/sample")" = 1fc815e5a5f606270d4fe5bc88c8b7d1d736b5ef057699b244b4a3793f7a70ba
"$bin" push-sample "$dir/sample" >"$dir/result"
test "$(digest "$dir/result")" = 8a08face7f5fc88bc04b8cee0f1b07532981041826b443f7cb5f68a10a61efda
cp "$dir/sample" "$dir/bad"
printf '\000' | dd of="$dir/bad" bs=1 seek=1144 conv=notrunc 2>/dev/null
reject "unexpected push control flow" push-sample "$dir/bad"
reject "short generator trace" push-trace "$report" "$dir/sample"
test "$("$bin" push-check "$push")" = true
"$bin" push-controls "$push" >"$dir/controls"
test "$(digest "$dir/controls")" = d05d695a23c4feaae3f01f72780259bbbb362e43a1c607d98b5980faf8aae2c9
test "$("$bin" push-compare "$push" "$report")" = true
test "$("$bin" push-compare-controls "$push" "$report")" = 55
test "$("$bin" push-visits "$push" "$here/paths.json")" = 286
sed 's/"rows": 1000000/"rows": 1000001/' "$report" >"$dir/bad"
reject "different generator rows" push-compare "$push" "$dir/bad"
sed '/"success_visits"/,$s/^    5,$/    4,/' "$here/paths.json" >"$dir/bad"
reject "synthetic visits differ from encoded paths success_visits" push-visits "$push" "$dir/bad"
echo 'push: 42 execution edits, 5 image edits, 22 report changes, 55 comparisons and 286 visit edits passed'

mkdir "$dir/push"
"$bin" push-stage-edits "$dir/input" "$dir/push" >"$dir/jobs"
test "$(wc -l <"$dir/jobs")" -eq 42
"$bin" summary-controls "$report" >"$dir/printed"
grep -Fxq 'Rejected 18 report changes' "$dir/printed"
"$bin" push-summary-controls "$push" >"$dir/printed"
grep -Fxq 'Synthetic returns 160 growth stops 80' "$dir/printed"
"$bin" archive "$report" "$report" "$report" >"$dir/summary"
test "$(digest "$dir/summary")" = f2943773c862ee5cc11aa421da9118cfb389898e42d81e08e9f5a2b53b4670e0
"$bin" push-archive "$push" "$report" "$here/paths.json" >"$dir/summary"
test "$(digest "$dir/summary")" = a4938f014d747ee2ebd4ebd7ec948ffb129cc718edf7f867384f26d831914d00
"$bin" push-archive-fresh "$push" "$report" "$here/paths.json" "$push" >"$dir/summary"
test "$(digest "$dir/summary")" = 66e5c2dab4be544f690b9017409bae703ecff94cf5689281a91981e15212f40f
cp "$report" "$dir/changed"
printf '\n' >>"$dir/changed"
if "$bin" summary "$dir/changed" >"$dir/out"; then exit 1; fi
reject "different fresh generator replay" archive-fresh "$report" "$report" "$report" "$dir/changed"
echo 'Matched archive summaries, checked interpreter diagnostics and rejected noncanonical observations.'
bash "$here/../receipt_test.sh" refill "$bin"
