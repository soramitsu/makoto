#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
[[ $# == 2 ]] || { echo "usage: $0 TABLE_CASES_JSON PROCESS_C" >&2; exit 2; }
work=$(mktemp -d "${TMPDIR:-/tmp}/table-replay.XXXXXXXX")
work=$(cd "$work" && pwd -P)
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
cp -- "$1" "$work/cases.json"
cp -- "$2" "$work/process.c"
if [[ -z ${TABLE_REPLAY:-} ]]; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    export TABLE_REPLAY="$work/target/debug/table_replay"
fi
if [[ -z ${TABLE_READER:-} ]]; then
    mkdir "$work/reader"
    cp -R "$here/../table_reader/Kamotsu.toml" "$here/../table_reader/src" "$work/reader/"
    "${KAMOTSU:-kamotsu}" --package "$work/reader" build >&2
    TABLE_READER="$work/reader/target/debug/table_reader"
fi
cd "$work"
"$TABLE_REPLAY" inputs cases.json > commands
"$here/observe.sh" cases cases.json process.c > requests
"$TABLE_REPLAY" replay cases.json requests "$here/../TableReplay.lean.inc" > replay
shasum -a 256 -c - <<'HASHES'
8e4c76396dcec4e474a01e5eda8e5ec18cddc7d048dae801f1d2dfc35a282da8  commands
3f233392f589ce9fa498e24f35002ca21d22cd7ec83179db570e4e6b7e2f5ff8  requests
088c252e36ec90d62fbf4b93c9a094fea8fb3814b924b24594c2a73568212689  replay
HASHES
refuse() {
    status=0
    "$TABLE_REPLAY" "$@" > out 2> err || status=$?
    test "$status" = 1
    test ! -s out
    grep -qx 'invalid table replay or descriptor observation' err
}
for change in '.[0].key=[255]' '.[0].fail_at=true' '.[0].op="invalid"' 'del(.[8])'; do
    jq "$change" cases.json > changed
    refuse inputs changed
done
for change in '.[3].previous=null' '.[1].attempts=true' '.[2].capacity=[]'; do
    jq "$change" cases.json > changed
    refuse replay changed requests "$here/../TableReplay.lean.inc"
done
cp "$here/../table_cases.c" .
cc -std=c11 -O2 -Wall -Wextra -Werror -DCAPTURE_TABLE_DESCRIPTORS table_cases.c -o capture
./capture < commands > lines 2> records
"$TABLE_REPLAY" proof-lines lines > actual
test "$(jq -c . actual)" = "$(jq -cs . lines)"
{ cat lines; printf '\n'; } > blank
refuse proof-lines blank
printf '%s\n' '[]' > wrong
refuse proof-lines wrong
"$TABLE_REPLAY" verify cases.json actual | cmp - requests
"$TABLE_REPLAY" capture actual records > module
test "$(grep -c '^theorem call' module)" = 35
test "$(grep -c '^theorem edit' module)" = 4
for change in '1d' '3s/^4 /5 /' '1s/ 0 / 1 /' '1s/0$/g/'; do
    sed "$change" records > changed
    refuse capture actual changed
done
echo 'Matched 35 operations and checked 306 descriptors.'
"$TABLE_REPLAY" proof-readers > readers
reports=()
while IFS= read -r name; do
    "$TABLE_READER" omissions process.c "$here/../table_reader/$name.c.in" \
        "$here/../table_reader/$name.json" > "$name.json"
    reports+=("$name.json")
done < readers
"$TABLE_REPLAY" proof-omissions process.c "${reports[@]}" > report
echo 'c87cd7f709e4b50a6bad76c33cfcba5baa05e61f3861d3107df60225d09aba6e  report' | shasum -a 256 -c -
for edit in 'PayloadC .mk_heap_free+=1' 'DispatchC .changed[1][1]+=1' 'SearchC .mk_fn27-=1'; do
    name=${edit%% *}
    mv "$name.json" original
    jq "${edit#* }" original > "$name.json"
    refuse proof-omissions process.c "${reports[@]}"
    mv original "$name.json"
done
payloads="$here/../payload_trace/modules"
"$TABLE_REPLAY" proof-payloads "$payloads" | cmp - "$payloads"
sed 's/^PayloadPool$/PayloadC/' "$payloads" > duplicate
refuse proof-payloads duplicate
