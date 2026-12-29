#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
temp=$(mktemp -d)
trap 'rm -rf "$temp"' EXIT
trap 'exit 1' HUP INT TERM
build() {
    mkdir -p "$temp/$1"
    cp -R "$2/Kamotsu.toml" "$2/src" "$temp/$1/"
    "${KAMOTSU:-kamotsu}" --package "$temp/$1" build >&2
}
if test "$#" -lt 1; then
    build length_read "$here"
    bin=$temp/length_read/target/debug/length_read
else
    bin=$1
fi
paths=$here/../release/prefix_paths
if test "$#" -lt 2; then
    build prefix_paths "$paths"
    prefix=$temp/prefix_paths/target/debug/prefix_paths
else
    prefix=$2
fi
digest() {
    shasum -a 256 < "$1" | cut -d ' ' -f 1
}
reject() {
    if "$bin" "$@" > "$temp/invalid" 2> "$temp/log" || test -s "$temp/invalid"; then
        echo "Unexpected length reader acceptance: $*" >&2
        exit 1
    fi
    test -s "$temp/log"
}
mode() {
    case "$1" in
        get_prefix) echo --decode ;;
        read_count) echo --dense ;;
        read_length) echo --wrapper ;;
        *) exit 1 ;;
    esac
}
fixture=$here/fixture.json
for name in get_prefix read_length read_count; do
    jq -c --arg name "$name" '.[$name]' "$fixture" > "$temp/$name"
done
"$bin" --decode "$temp/get_prefix" > "$temp/rows"
test "$(digest "$temp/rows")" = 3513145f8c57c1b4eff854287cf1288baff8eb7677d9464cf440bb0605ef0b88
test "$("$bin" --wrapper "$temp/read_length")" = 12
test "$("$bin" --dense "$temp/read_count")" = 12
template=$here/../LengthRead.lean.inc
source=$temp/LengthReadCandidate.lean
"$bin" --theorem "$temp/rows" "$template" > "$source"
test "$(digest "$source")" = 1677143dd0ad56df23abba8b86d4937f627076138f3f478ab23b24d4d3406c2f


# The Core selector supplies a checked digest and named, retained ranges.
# Derive both calls from the addresses of the corresponding callees.
jq -c '{
    digest:"81ef8da6af39cae9bf3da9445cd1499f7aa0c2a5cf2efe85f0226b7c2496cde4",
    entries: (with_entries(.key = "payload::" + .key | del(.value.target)) +
             {"payload::read_word":{"base":.get_prefix.target}})}' "$fixture" > "$temp/selected"
"$bin" --linked "$temp/selected" "$template" > "$temp/linked"
sed -n '1p' "$temp/linked" | jq -e \
    '.=={"payload::get_prefix":99,"payload::read_length":12,"payload::read_count":12}' >/dev/null
sed '1d' "$temp/linked" | cmp - "$source"
"$bin" --cli "$temp/selected" "$template" > "$temp/cli"
test "$(sed -n '1p' "$temp/cli")" = "{'payload::get_prefix': 99, 'payload::read_length': 12, 'payload::read_count': 12}"
sed '1d' "$temp/cli" | cmp - "$source"
for edit in '.digest="wrong"' 'del(.entries["payload::get_prefix"])' \
            '.entries["payload::read_word"].base+=4' '.entries["payload::read_length"].base+=4' \
            '.entries["payload::read_count"].code[8]+=1'; do
    jq -c "$edit" "$temp/selected" > "$temp/change"
    reject --linked "$temp/change" "$template"
done
echo 'Matched both linked summaries and rejected five Core and call edits.'

# The independent release decoder interprets a different machine body.
xxd -r -p "$paths/prefix.hex" > "$temp/body"
"$prefix" container "$temp/body" "$paths/bounds.lean.inc" > "$temp/container"
jq -c '.[0]' "$temp/container" > "$temp/release"
"$bin" --theorem "$temp/release" "$template" > "$temp/FromRelease.lean"
cmp "$source" "$temp/FromRelease.lean"
jq -jr '.[1]' "$temp/container" >> "$temp/FromRelease.lean"
test "$(digest "$temp/FromRelease.lean")" = 734599e04a2ef977da393d1840e0f6770079e124954d52fb2d55474f21163011
echo 'Matched 2,560 digit transitions and both Lean modules.'

for edit in '.base+=4' '.target+=4' '.code+=[0]' 'del(.code[-1])' '.code[61]=4294967296' \
            '.code[0]=-1' 'del(.target)' '.code[14]=335544320'; do
    jq -c "$edit" "$temp/get_prefix" > "$temp/change"
    reject --decode "$temp/change"
done
reject --wrapper "$temp/read_count"
reject --dense "$temp/read_length"
for edit in 'del(.[2])' '.[0]+=["fail"]' '.[8][255]="wrong"' '.[9][1]=null'; do
    jq -c "$edit" "$temp/rows" > "$temp/change"
    reject --theorem "$temp/change" "$template"
done
reject --theorem "$temp/rows"
reject --theorem "$temp/rows" "$temp/rows"
echo 'Rejected 16 malformed inputs, modes and template changes.'

jq -r '
    to_entries[] | .key as $name | .value as $fn | range(0; $fn.code|length) as $i |
    ($fn | .code[$i] |= (if .%2 == 0 then .+1 else .-1 end)) as $edited |
    "\($name) \($edited|tojson)"' "$fixture" > "$temp/edits"
count=0
while read -r name packet; do
    printf '%s' "$packet" > "$temp/change"
    reject "$(mode "$name")" "$temp/change"
    count=$((count+1))
done < "$temp/edits"
test "$count" = 123
jq -r '.length_read[] | [(.caller|split("::")[1]), .offset, .mask] | @tsv' \
    "$here/../release/controls/word_cases.json" > "$temp/controls"
count=0
while read -r name offset mask; do
    jq -c --argjson i "$((offset/4))" --argjson bit "$mask" '
        .code[$i] |= (if ((. / $bit | floor) % 2) == 0 then .+$bit else .-$bit end)' \
        "$temp/$name" > "$temp/change"
    reject "$(mode "$name")" "$temp/change"
    count=$((count+1))
done < "$temp/controls"
test "$count" = 20
echo 'Rejected 123 one-bit changes and 20 linked caller controls.'

if test "${LENGTH_READ_CHECK_LEAN:-0}" = 1; then
    jq -c '.[9][1]="fail"' "$temp/rows" > "$temp/change"
    "$bin" --theorem "$temp/change" "$template" > "$temp/Changed.lean"
    cd "$here/../../lean"
    export LEAN_PATH="$temp"
    for module in LengthReadCandidate FromRelease; do
        lean -j1 -DwarningAsError=true -R "$temp" -o "$temp/$module.olean" "$temp/$module.lean"
        leanchecker "$module"
    done
    if lean -j1 -DwarningAsError=true -R "$temp" "$temp/Changed.lean" > "$temp/log" 2>&1; then
        echo 'Accepted a changed tenth digit' >&2
        exit 1
    fi
    grep -q 'error:' "$temp/log"
    echo 'Lean replayed both modules and rejected a changed tenth digit.'
fi
