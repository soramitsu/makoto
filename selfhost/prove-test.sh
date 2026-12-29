#!/bin/sh
# The producer reads no evidence. Re-submit every successful serialization
# to a second executable with only the graph and expected names as inputs.
set -eu
prove=${1:?supply makoto-prove}
direct=${2:?supply makoto-direct}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-prove.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
base=sha256:ea29ea675b91424f141440cb89f7823450de10415dae0543edfd2960f4a7557a
goal=sha256:21afe5c1d6a81e6603df8c93195ef81abd486f2ab6422b53805566d8de43847b
id='demo::test#s1.assert.1'
check() {
    printf '%s\n%s\n%s\n' "$base" "$goal" "${4-$id}" > "$tmp/header"
    printf '%b' "$2" > "$tmp/graph"
    cat "$tmp/header" "$tmp/graph" > "$tmp/input"
    status=0
    "$prove" < "$tmp/input" > "$tmp/evidence" 2> "$tmp/diag" || status=$?
    if [ -z "${3-}" ]; then
        if [ "$status" != 1 ] || [ -s "$tmp/evidence" ]; then
            echo "Expected open goal for $1" >&2
            exit 1
        fi
        return
    fi
    printf '{"base":"%s","goal":"%s","id":"%s","profile":"makoto-linear/4","translation":"direct","weights":%s}' \
        "$base" "$goal" "$id" "$3" > "$tmp/want"
    if [ "$status" != 0 ] || ! cmp "$tmp/evidence" "$tmp/want"; then
        echo "Unexpected witness for $1" >&2
        exit 1
    fi
    { cat "$tmp/header" "$tmp/evidence"; printf '\n'; cat "$tmp/graph"; } > "$tmp/packet"
    "$direct" < "$tmp/packet"
}
closed='1,1,1\n0,0\n0,1\n'
check closed "$closed" '[[1]]'
check minimum '1,1,1\n1,1,0,9223372036854775808\n0,1\n' '[[1]]'
# x <= 2 and (x >= 3 or x >= 4). The second branch retains a redundant row.
split='2,4,2\n1,1,3,0,0,1,0\n1,0,2,0,1,1,0\n1,1,4,0,0,1,0\n4,0,2\n3,1\n1,1\n'
check split "$split" '[[1,1],[1,0,1]]'
# x >= 0, y >= x and y <= -1.
check cycle '3,3,3\n1,0,0,0,0,1,0,0,0,0\n1,0,0,0,1,1,0,0,1,0\n1,1,1,0,0,0,0,1,1,0\n2,1\n1,1\n0,1\n' '[[1,1,1]]'
check invalid-id "$closed" '' 'bad"id'
check empty-id "$closed" '' ''
check truncated '1,1,1\n0,0\n0,1'
check false '1,1,1\n1,0,1,0\n0,1\n'
check one-open-branch "$(printf '%s' "$split" | sed 's/1,0,2,0/1,0,3,0/')"
# The affine pass uses nonunit multipliers. Row order follows expansion.
check scaled '2,2,2\n1,1,1,0,0,2,0\n1,0,0,0,1,1,0\n0,1\n1,1\n' '[[2,1]]'
# 2x + 3y >= 1, x <= 0, y <= 0.
check affine '3,3,3\n1,1,1,0,0,2,0,0,3,0\n1,0,0,0,1,1,0,0,0,0\n1,0,0,0,0,0,0,1,1,0\n2,1\n1,1\n0,1\n' '[[1,2,3]]'
# The same constraints permit equality when the right hand side is zero.
check affine-feasible '3,3,3\n1,0,0,0,0,2,0,0,3,0\n1,0,0,0,1,1,0,0,0,0\n1,0,0,0,0,0,0,1,1,0\n2,1\n1,1\n0,1\n'
# The affine search accepts 48-bit coefficient magnitudes. Replay the
# old 31-bit boundary and the largest representable multiplier, then
# check the first out-of-range value and a feasible neighboring system.
check wide '2,2,2\n1,1,1,0,0,2147483648,0\n1,0,0,0,1,1,0\n0,1\n1,1\n' '[[2147483648,1]]'
check maximum '2,2,2\n1,1,1,0,0,281474976710655,0\n1,0,0,0,1,1,0\n0,1\n1,1\n' '[[281474976710655,1]]'
check unsupported '2,2,2\n1,1,1,0,0,281474976710656,0\n1,0,0,0,1,1,0\n0,1\n1,1\n'
check maximum-feasible '2,2,2\n1,0,0,0,0,281474976710655,0\n1,0,0,0,1,1,0\n0,1\n1,1\n'
# Opposing 16-by-16 products exceed the 256 live rows available to
# ordinary elimination. Equal projections may share one derivation.
# A tighter row must survive the first projection.
dense() {
    printf '3,4,48\n'
    printf '1,1,%s,0,0,1,0,0,1,0\n' "$1"
    printf '1,0,0,0,0,1,0,0,1,0\n'
    printf '1,0,0,0,1,1,0,0,0,0\n'
    printf '1,0,0,0,0,0,0,1,1,0\n'
    i=0
    while [ "$i" -lt 16 ]; do
        printf '3,1\n2,1\n'
        if [ "$i" = 0 ]; then printf '0,1\n'; else printf '1,1\n'; fi
        i=$((i + 1))
    done
}
dense 1 > "$tmp/graph"
cat "$tmp/header" "$tmp/graph" > "$tmp/input"
"$prove" < "$tmp/input" > "$tmp/evidence"
{ cat "$tmp/header" "$tmp/evidence"; printf '\n'; cat "$tmp/graph"; } > "$tmp/packet"
"$direct" < "$tmp/packet"
dense 0 > "$tmp/graph"
{ cat "$tmp/header" "$tmp/evidence"; printf '\n'; cat "$tmp/graph"; } > "$tmp/packet"
if "$direct" < "$tmp/packet" 2>/dev/null; then exit 1; fi
cat "$tmp/header" "$tmp/graph" > "$tmp/input"
status=0
"$prove" < "$tmp/input" > "$tmp/evidence" 2> "$tmp/diag" || status=$?
[ "$status" = 1 ] && [ ! -s "$tmp/evidence" ] || exit 1
echo 'Direct proof search, independent serialized replay and open goal checks passed'
