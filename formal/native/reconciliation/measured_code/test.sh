#!/bin/sh
# The sparse image models the retained branch layout and callback table.
# The compiler and parser qualify separately on real object files.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
trap 'exit 1' HUP INT TERM
build() {
    mkdir "$dir/$1"
    cp -R "$here/../$1/src" "$here/../$1/Kamotsu.toml" "$dir/$1/"
    "${KAMOTSU:-kamotsu}" --package "$dir/$1" build >&2
    echo "$dir/$1/target/debug/$1"
}
bin=${1:-$(build measured_code)}
rows=${2:-$(build capture_rows)}
digest() {
    if command -v sha256sum >/dev/null; then sha256sum "$1" | cut -c1-64
    else shasum -a 256 "$1" | cut -c1-64
    fi
}
reject() {
    if "$bin" "$@" >"$dir/out" 2>"$dir/error"; then
        echo "accepted changed $1 inputs" >&2
        exit 1
    fi
    test ! -s "$dir/out"
}

evidence=$here/fixtures/evidence.json
index=$here/fixtures/index.json
image=$dir/measure
code=$dir/code
xxd -r "$here/fixtures/measure.hex" >"$image"
jq -r '.functions[] | "\(.[0]) \(.[1]) \(.[2])"' "$index" |
    while read -r entry offset size; do
        bytes=$(dd if="$image" bs=1 skip="$offset" count="$size" 2>/dev/null | xxd -p | tr -d '\n')
        printf '[%s,"%s"]\n' "$entry" "$bytes"
    done | jq -s . >"$code"

"$bin" capture "$evidence" "$code" "$index" "$image" >"$dir/capture"
test "$(digest "$dir/capture")" = c3f21620f2289e673082e5b676d2b999d49b260d1ad57caf542a916861db30bd
"$bin" request "$dir/capture" "$code" "$index" "$image" >"$dir/request"
"$rows" image "$dir/request" >"$dir/edits"
"$bin" controls "$dir/edits" "$code" "$index" "$image" >"$dir/labels"
test "$(digest "$dir/labels")" = df3630bc61d0903fc333b0215689aeecab6fff97542c515e630bcb9c8144da3d
echo 'Verified the column builder, growth calls, dispatch and receipts. Rejected 8,288 bit edits and 8 focused edits.'

"$bin" seed "$dir/capture" "$code" "$index" "$image" >"$dir/generator"
test "$(digest "$dir/generator")" = f594cecad09f0ab50d8aea5917ad8f20b2ee8a698f9b6f6f5fd16df039bb097d
"$bin" seed-controls "$dir/capture" "$code" "$index" "$image" >"$dir/generator"
test "$(digest "$dir/generator")" = b4ac89f9da91a5ec37f2a151662ef3ad35edac2127962f944cd1351615de0009
echo 'Verified the six draw sites and three vector loads. Rejected 4,640 bit edits and 16 focused edits.'

# The model is deliberately outside the pinned release.
cp "$evidence" "$dir/manifest.json"
reject snapshot "$dir" "$dir/copy"
grep -Fxq 'changed measured manifest' "$dir/error"
test ! -e "$dir/copy"
jq '.[7][1] = "other"' "$dir/edits" >"$dir/bad"
reject controls "$dir/bad" "$code" "$index" "$image"
jq '.[7][3] += 1' "$dir/edits" >"$dir/bad"
reject controls "$dir/bad" "$code" "$index" "$image"
for edit in '.[5][1] |= .[8:]' '.[1][0] += 4' '.[9][0] = .[11][0]'; do
    jq "$edit" "$code" >"$dir/bad"
    reject capture "$evidence" "$dir/bad" "$index" "$image"
done
for edit in '.patches += [[4294981196]]' '.patches[-1][3] = 2' 'del(.patches[1])' '.sections += [.sections[3]]'; do
    jq "$edit" "$index" >"$dir/bad"
    reject capture "$evidence" "$code" "$dir/bad" "$image"
done
jq '.main.setup[0] += 1' "$dir/capture" >"$dir/bad"
reject seed "$dir/bad" "$code" "$index" "$image"
jq '.sections[2][3] = 47' "$index" >"$dir/bad"
reject seed "$dir/capture" "$code" "$dir/bad" "$image"
printf '\001' >>"$image"
reject capture "$evidence" "$code" "$index" "$image"
reject seed "$dir/capture" "$code" "$index" "$image"
echo 'Rejected changed pins, mutation plans, function extents, fixups, sections, bindings and handoff.'
