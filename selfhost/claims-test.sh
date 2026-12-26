#!/bin/sh
# The observer supplies statements only. Check framing and fail-closed
# handling here. statement-test.sh exercises the actual proof logic.
set -eu
claims=${1:?supply makoto-claims}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-claims.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM

input='{"definitions":"a\nb","goals":[["foo",[[1,"[,]]"]],[],["True"],"True",[]],["bar",[],[],[],"x\n  → y",["x"]]]}'
printf '%s' "$input" | "$claims" extract > "$tmp/output"
printf 'a\nb\000foo\000True\000bar\000x\n  → y\000' > "$tmp/expected"
cmp "$tmp/output" "$tmp/expected"
reject() {
    status=0
    printf '%s' "$1" | "$claims" extract > "$tmp/output" 2> "$tmp/log" || status=$?
    if [ "$status" != 1 ] || [ -s "$tmp/output" ]; then
        echo "Incorrect acceptance or partial extraction for $1" >&2
        exit 1
    fi
}
reject ""
reject "$input$input"
reject '{"definitions":"","goals":[]}'
reject '{"definitions":"","goals":[["foo",[],[],[],"True",[]]'
reject '{"definitions":"","goals":[["id",[],[],"True",[]]]}'
reject '{"definitions":"\u0000","goals":[["id",[],[],[],"True",[]]]}'
reject '{"definitions":"a","goals":[["id",[],[],[],"True",[],[]]]}'
reject '{"definitions":"a","goals":[["id",[],[],[],null,[]]]}'
# The per-statement bound applies to decoded bytes. Keep the original
# definition and id field limits independent of statement growth.
large_record() {
    printf '{"definitions":"d","goals":[["%*s",[],[],[],"%*s\\n",[]]]}' "$1" '' "$2" ''
}
large_record 65535 262142 | "$claims" extract > "$tmp/output"
printf 'd\000%65535s\000%262142s\n\000' '' '' > "$tmp/expected"
cmp "$tmp/output" "$tmp/expected"
oversize() {
    status=0
    large_record "$1" "$2" > "$tmp/oversized"
    "$claims" extract < "$tmp/oversized" > "$tmp/output" 2> "$tmp/log" || status=$?
    [ "$status" = 1 ] && [ ! -s "$tmp/output" ] || exit 1
}
oversize 65536 262142
oversize 65535 262143
echo 'Statement extraction and malformed stream controls passed.'
