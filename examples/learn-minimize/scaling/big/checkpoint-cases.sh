#!/bin/sh
# Read all four checkpoints in the writer, then compare both independent
# offline readers against the complete final table and message.
set -eu
[ "$#" -eq 3 ] || exit 2
writer=$1 inspect=$2 trace=$3
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-checkpoints.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
mkdir "$tmp/run"
file=$tmp/run/run.json
"$writer" "$file"
cp "$file" "$tmp/original"
status=0
"$writer" "$file" > "$tmp/stdout" 2> "$tmp/stderr" || status=$?
[ "$status" -eq 1 ] && [ ! -s "$tmp/stdout" ] && [ -s "$tmp/stderr" ] || exit 1
cmp "$file" "$tmp/original"
find "$tmp/run" -print > "$tmp/entries"
[ "$(wc -l < "$tmp/entries")" -eq 2 ]

"$inspect" learn --inspect "$file" > "$tmp/table"
"$trace" --inspect "$file" > "$tmp/reference"
cmp "$tmp/table" "$tmp/reference"
"$inspect" learn --inspect "$file" --json > "$tmp/message"
"$trace" --json --inspect "$file" > "$tmp/reference"
cmp "$tmp/message" "$tmp/reference"

# Pin the decimal expansion of -(3 << 5000) independently of both readers.
wide=$(sed -n 's/^[*]    2  \[-9, 3\] -> \(-[0-9]*\)$/\1/p' "$tmp/table")
if command -v sha256sum >/dev/null 2>&1; then
    digest=$(printf '%s' "$wide" | sha256sum)
else
    digest=$(printf '%s' "$wide" | shasum -a 256)
fi
[ "${digest%% *}" = 936025eb0ca3af44ec83a302571e47058f7823266e776f466dd8fffa6af6fef8 ]
cmp "$tmp/table" - <<TABLE
cost::loss(BigInt, [i8; 1]) -> BigInt
     1  [4, 3] -> 17
*    2  [-9, 3] -> $wide
     3  [7, 3] -> $wide
outside [-10, 3] -> 1
Best measured output $wide at [-9, 3], evaluation 2 of 3.
TABLE
cmp "$tmp/message" - <<JSON
{"kind":"learn","report":{"best":{"evaluation":1,"input":["-9","3"],"value":"$wide"},"domain":{"kind":"box","max":[null,"3"],"min":["-9",null]},"evaluations":3,"guide":"cost::near","input_types":["BigInt","[i8; 1]"],"item":"cost::loss","observations":[{"input":["4","3"],"value":"17"},{"input":["-9","3"],"value":"$wide"},{"input":["7","3"],"value":"$wide"}],"output_type":"BigInt","outside_domain":[{"input":["-10","3"],"value":"1"}],"schema":"makoto.learn.observations.v1","teacher_model":"sha256:12"},"schema":"makoto.kamotsu.message.v0"}
JSON
