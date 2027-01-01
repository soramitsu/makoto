#!/bin/sh
# Run the saved search Core with the same probes as the package launcher.
set -eu
root=$(CDPATH='' cd "$(dirname "$0")/../../.." && pwd -P)
replay=$1
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-lookup-replay.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
core=$root/crates/makoto-core/tests/golden/search.core.json
teacher=search::binary_search
other=search::second
keys=$root/examples/learn/keys.json
refuse() {
    rc=0
    "$replay" --lookup "$@" > "$tmp/out" 2> "$tmp/err" || rc=$?
    test "$rc" = 1 && test ! -s "$tmp/out" && grep -Fxq 'learn-replay: finite comparison refused' "$tmp/err"
}

# The 33rd key must have no effect on the measured prefix. Each visit
# takes eleven steps to go right, twelve to go left or thirteen to hit.
# Count three initial steps per call and four more for each miss.
jq '. + [4294967295]' "$keys" > "$tmp/long"
"$replay" --lookup "$core" "$teacher" "$tmp/long" > "$tmp/out"
jq -e '. == {probe_keys:32,probe_queries:34,indices:[null,range(32),null],teacher_steps:1840}' "$tmp/out" >/dev/null

# The second function is a control, independent of the fitter. Substituting
# lo for mid on a hit preserves membership for this panel but changes which
# occurrence of 9 is returned. Check both indices before comparing them.
printf '%s\n' '[9,9,11]' > "$tmp/ties"
jq -cS '.fns += [(.fns[-1] | .name.name = "second")]' "$core" > "$tmp/pair"
"$replay" --lookup "$tmp/pair" "$teacher" "$tmp/ties" "$other" > "$tmp/out"
printf '%s\n' '{"probe_keys":3,"probe_queries":4,"indices":[null,1,2,null],"teacher_steps":103,"candidate_steps":103}' > "$tmp/want"
cmp "$tmp/want" "$tmp/out"
sed 's/"Some":{"Copy":7}/"Some":{"Copy":2}/2' "$tmp/pair" > "$tmp/changed"
"$replay" --lookup "$tmp/changed" "$other" "$tmp/ties" > "$tmp/out"
printf '%s\n' '{"probe_keys":3,"probe_queries":4,"indices":[null,0,2,null],"teacher_steps":103}' > "$tmp/want"
cmp "$tmp/want" "$tmp/out"
refuse "$tmp/changed" "$teacher" "$tmp/ties" "$other"
refuse "$tmp/changed" "$other" "$keys"

jq -cS '.fns[-1].ensures = []' "$core" > "$tmp/unsealed"
refuse "$tmp/unsealed" "$teacher" "$keys"
refuse "$core" "$teacher" "$keys" "$teacher"
refuse "$core" main::main "$keys"
printf '%s\n' '[2,1]' > "$tmp/unsorted"
refuse "$core" "$teacher" "$tmp/unsorted"
refuse "$core" "$teacher" "$keys" ''
refuse "$core" "$teacher" "$keys" "$other" extra
echo 'Search indices, step totals and refusal checks passed.'
