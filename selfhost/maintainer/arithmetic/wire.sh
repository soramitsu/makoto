#!/bin/sh
# Change one input to a known one-row contradiction. Require failure with
# no output, distinguishing a normal rejection from an abort.
set -eu
direct=${1:?supply makoto_direct}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/arith-wire.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
base=sha256:ea29ea675b91424f141440cb89f7823450de10415dae0543edfd2960f4a7557a
goal=sha256:21afe5c1d6a81e6603df8c93195ef81abd486f2ab6422b53805566d8de43847b
id='demo::test#s1.assert.1'
valid='1,1,1\n0,0\n0,1\n'
check() {
    printf '%s\n%s\n%s\n' "$base" "$goal" "${5-$id}" > "$tmp/packet"
    printf '{"base":"%s","goal":"%s","id":"%s",%s"profile":"makoto-linear/4","translation":"direct","weights":%s}\n' \
        "$base" "$goal" "$id" "${6-}" "$3" >> "$tmp/packet"
    printf '%b' "$4" >> "$tmp/packet"
    status=0
    "$direct" < "$tmp/packet" > "$tmp/output" || status=$?
    if [ "$status" != "$2" ] || [ -s "$tmp/output" ]; then
        echo "Unexpected direct verdict for $1, exit $status." >&2
        exit 1
    fi
}
check valid 0 '[[1]]' "$valid"
check prepared-direct 1 '[[1]]' "$valid" "$id" '"prepared":true,'
check substituted-id 1 '[[1]]' "$valid" "$id.other"
check zero 1 '[[0]]' "$valid"
check noncanonical 1 '[[01]]' "$valid"
check wrong-row-count 1 '[[1,1]]' "$valid"
check extra-branch 1 '[[1],[1]]' "$valid"
check missing-branch 1 '[]' "$valid"
check bad-graph 1 '[[1]]' "${valid}\n"
check false-graph 1 '[[1]]' '1,1,1\n1,0,1,0\n0,1\n'
echo 'Direct graph, weight and identity controls passed.'
