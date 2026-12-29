#!/bin/sh
# Compare both plans and the instruction offsets against the original lift.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
temp=$(mktemp -d)
trap 'rm -rf "$temp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$temp/"
    "${KAMOTSU:-kamotsu}" --package "$temp" build >&2
    bin=$temp/target/debug/array_plans
else
    bin=$1
fi

digest() {
    shasum -a 256 < "$1" | cut -d ' ' -f 1
}

reject() {
    if "$bin" "$1" "$temp/edit" > "$temp/out" 2> "$temp/error" || [ -s "$temp/out" ]; then
        echo "Unexpected acceptance of $1 $2" >&2
        exit 1
    fi
}

for mode in read write; do
    case "$mode" in
        read)
            fixture=$here/reader.hex
            body=4c1c555aa95264c5d04ed18945657ca0d47895f7c0c472a151e1ab279696b9a7
            result=08aaef516529fea61c386ef14a6330c323e5efd09fd700cb26a41e3604e89898
            ;;
        write)
            fixture=$here/../array_paths/writer.hex
            body=e7dbaf2268a25ea2f49a65c14fbb2f65f8030005852d85f7d2028a69d2862659
            result=500d79ff9b62da4dca81ac80ade4b2e62ad3f138e487e061b053615e107a014a
            ;;
    esac
    xxd -r -p "$fixture" > "$temp/body"
    test "$(digest "$temp/body")" = "$body"
    "$bin" "$mode" "$temp/body" > "$temp/reference"
    test "$(digest "$temp/reference")" = "$result"
    sed '$d' "$fixture" | xxd -r -p > "$temp/edit"
    reject "$mode" truncated

    # Only the instruction spans in the direct-address proof are inspected.
    # The progress argument has separate obligations for all other paths.
    words=$(wc -l < "$fixture")
    jq -r --argjson n "$words" '.[1] as $pc | range($n) as $i |
        [$i, ($pc | index(4*$i) != null)] | @tsv' "$temp/reference" > "$temp/edits"
    while read -r i seen; do
        awk -v line="$((i+1))" '
            NR==line {
                digit=index("0123456789abcdef",substr($0,2,1))
                $0=substr($0,1,1) substr("1032547698badcfe",digit,1) substr($0,3)
            }
            { print }
        ' "$fixture" | xxd -r -p > "$temp/edit"
        if [ "$seen" = true ]; then
            reject "$mode" "$i"
            grep -Fxq "$(printf 'unexpected instruction at +0x%x' "$((4*i))")" "$temp/error"
        else
            "$bin" "$mode" "$temp/edit" > "$temp/out"
            cmp "$temp/reference" "$temp/out"
        fi
    done < "$temp/edits"
done
echo 'Matched the three header layouts and all 229 single-bit edits'
