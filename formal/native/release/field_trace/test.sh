#!/bin/sh
# Use the original signed observations as a reference, including cumulative
# store offsets. No generated receipt is used to seed the interpreter.
set -eu
export LC_ALL=C
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
ref=$here/../field_paths
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
binary() {
    dir=$1
    name=${dir##*/}
    if [ -n "${2-}" ]; then
        echo "$(CDPATH='' cd -- "$(dirname "$2")" && pwd)/$(basename "$2")"
        return
    fi
    mkdir "$tmp/$name"
    cp -R "$dir/Kamotsu.toml" "$dir/src" "$tmp/$name/"
    "${KAMOTSU:-kamotsu}" --package "$tmp/$name" build >&2
    echo "$tmp/$name/target/debug/$name"
}
trace=$(binary "$here" "${1-}")
paths=$(binary "$ref" "${2-}")
calls=$(binary "$here/../../checked_calls" "${3-}")
cd "$tmp"
digest() { shasum -a 256 < "$1" | cut -d ' ' -f 1; }
reject() {
    expected=$1
    shift
    if "$@" > result 2> error; then
        echo "Accepted $*" >&2
        exit 1
    else
        test "$?" = 1
    fi
    test ! -s result
    grep -Fxq "$expected" error
}
refuse() { reject 'invalid field backpatch trace' "$trace" "$@"; }
for name in payload wrapper seal; do
    jq -r ".$name" "$ref/effects.json" | xxd -r -p > "$name"
    # The signed fixture is little-endian. Read as octets on any host.
    od -A n -t u1 -v "$name" | jq -s '[range(0;length;4) as $i |
        .[$i] + 256*.[$i+1] + 65536*.[$i+2] + 16777216*.[$i+3]]' > "$name.json"
done
jq -c --slurpfile p payload.json --slurpfile w wrapper.json --slurpfile s seal.json \
    '{entries:{"payload::finish_field":{base:.facts[0],code:$p[0]},
               "encoder::finish_field":{base:17028,code:$w[0]},
               "encoder::seal":{base:17256,code:$s[0]},"frame::seal_frame":{base:17708}}}' \
    "$ref/effects.json" > selected
jq -c '{imports:.facts[1]}' "$ref/effects.json" > linkage
"$paths" cases > catalog
"$trace" meta selected linkage > metadata
"$trace" observe metadata payload catalog > observation
jq -cS . observation > canonical
test "$(digest canonical)" = ec3b6c747b09c1524f5df52796343a377f5bb0120e9f1d58633d0fece6088456
"$trace" widths > widths.json
test "$(digest widths.json)" = 76d5c8db52440b1c2b0f5eabd25b5a2f713256bf9ee727c652967da2f094a882
"$trace" guards observation > guards.json
"$paths" guards guards.json > goals
"$trace" overlap goals "$here/../../LengthWrite.lean.inc" "$ref/partition.lean.inc" > LengthWriteCandidate.lean
test "$(digest LengthWriteCandidate.lean)" = 8be3a610c600c42c484b099142c16432e1e9d6de10d2cd35969b3075cca9840a

"$trace" packet selected > mark-call
"$trace" seal-packet selected > seal-call
"$calls" rows mark-call > marked
"$calls" rows seal-call > sealed
"$trace" states selected marked sealed > states.json
jq -cS . states.json > actual
jq -cS '{finish_field:.[1],seal:.[2]}' "$here/../../checked_buffers/fixtures/wrappers.json" > expected
cmp actual expected
jq '.[0] |= .[:-1]' marked > stale
refuse states selected stale sealed
jq '.[0][1]=0' sealed > stale
refuse states selected marked stale
jq '.imports |= map(select(.[1]!="_memmove"))' metadata > stale
refuse observe stale payload catalog
jq '(.imports[] | select(.[1]=="_memmove") | .[0]) += 4' metadata > stale
refuse observe stale payload catalog
grep -q 'invalid field move' error
jq '.[1:]' catalog > stale
refuse observe metadata payload stale
refuse observe metadata payload catalog extra
"$trace" facts selected linkage observation > facts.json
"$paths" edits facts.json payload wrapper seal > edits.json
for i in 0 1 2 3 4 5 6 7 8; do
    "$trace" edit edits.json "$i" > changed
    case "$i" in
        7|8) kind=changed-mark
            if [ "$i" = 8 ]; then kind=changed-seal; fi
            "$trace" "$kind" selected changed > packet
            reject 'invalid checked caller or replay plan' "$calls" rows packet ;;
        *) refuse observe metadata changed catalog ;;
    esac
done
echo 'Matched 48 field traces, both full wrappers and the overlap theorem. Rejected nine instruction edits and six malformed requests.'
