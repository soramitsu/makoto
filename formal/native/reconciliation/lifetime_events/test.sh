#!/bin/sh
# Retained stream hashes from the original independent lifetime model.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$dir/"
    "${KAMOTSU:-kamotsu}" --package "$dir" build >&2
    bin=$dir/target/debug/lifetime_events
else
    bin=$1
fi
digest() {
    if command -v sha256sum >/dev/null; then sha256sum "$1" | cut -c1-64
    else shasum -a 256 "$1" | cut -c1-64
    fi
}
"$bin" inputs >"$dir/requests"
"$bin" outputs >"$dir/events"
"$bin" expected >"$dir/report"
test "$(digest "$dir/requests")" = 862d1de8643cebe025135400469244c5c38cf97a62bc8b488e2b6a82baf12116
events=54374fa377c0eaa0f4290c5abe734c88943e7967da7513295c1ba29f18fe1523
test "$(digest "$dir/events")" = "$events"
test "$(digest "$dir/report")" = 1defc02efb7cece5fbac0a9b0be61b4cd22c13ae1e493a51530db1cb3cc03ece
"$bin" audit "$dir/report" "$dir/requests" "$dir/events" >"$dir/counts"
test "$(cat "$dir/counts")" = '{"drops":1296,"releases":5248,"calls":59,"event_edits":36741,"batch_edits":208}'
reject() {
    if "$bin" audit "$1" "$dir/requests" "$2" >"$dir/log" 2>"$dir/error"; then exit 1; fi
    test ! -s "$dir/log"
    grep -Fx "$3" "$dir/error" >/dev/null
}
# Pass the stream digest checks for the second refusal. The independent
# decoder must reject the changed lane before any subtotal comparison.
sed '2s/1 5 1 0/1 5 1 1/' "$dir/events" >"$dir/changed"
reject "$dir/report" "$dir/changed" 'transcript digest'
sed "s/$events/$(digest "$dir/changed")/" "$dir/report" >"$dir/wrong"
reject "$dir/wrong" "$dir/changed" 'release order'
sed 's/"capacity":65535/"capacity":65534/g' "$dir/report" >"$dir/wrong"
reject "$dir/wrong" "$dir/events" 'batch capacity'
if "$bin" controls "$dir/report" "$dir/wrong" >"$dir/log" 2>"$dir/error"; then exit 1; fi
grep -Fx 'changed lifetime report' "$dir/error" >/dev/null
"$bin" controls "$dir/report" "$dir/report" >"$dir/fields"
test "$(cat "$dir/fields")" = '{"changed_fields":["profiles","batches","all_drops","stdin_sha256","stdout_sha256","column_bytes"]}'
echo 'Matched 1,296 lifetime traces. Rejected 36,741 event changes and 208 batch changes.'
