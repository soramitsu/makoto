#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")/.." && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/arena-inputs.XXXXXXXX")
work=$(cd "$work" && pwd -P)
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
. "$here/arena_inputs/observe.sh"
build_capture_tool arena_inputs ARENA_INPUTS
cd "$work"
reject() {
    local rc=0
    "$ARENA_INPUTS" "$@" > out 2> err || rc=$?
    [[ $rc == 1 && ! -s out && -s err ]]
}
printf '%s' '[18446744073709551615,[[[4]],[[5]]],[[0]]]' > observed
reject observe observed 2 1
[[ $("$ARENA_INPUTS" observe observed 1 1) == '[[[[4]]],[[1,[[5]]]],18446744073709551615,[[0]]]' ]] || exit 1
[[ $(cat prefix.json) == '[18446744073709551615,[[[4]]],[[5]]]' ]] || exit 1
[[ $(cat calls.json) == '[[[4]]]' ]] || exit 1
[[ $("$ARENA_INPUTS" tuple record.json 'fields cleanup calls' 0) == '[[[0]],[[[5]]],[[[4]]]]' ]] || exit 1
reject observe observed 1 1
reject record record.json 'fields missing'
reject prefix calls.json 2
printf '%s' '{"a":"before","\u0061":"after"}' > duplicate
reject compact duplicate
reject pin observed
printf '%s' '[[1,2],[],[3]]' > parts
[[ $("$ARENA_INPUTS" chain parts) == '[1,2,3]' ]] || exit 1
printf '%s' '[[" a ","","b"]]' > lines
printf ' a \n\nb\n' > expected
"$ARENA_INPUTS" lines lines /0 | cmp expected -
echo 'Checked exact address tokens, cleanup, projection and framing. Rejected six invalid inputs.'
