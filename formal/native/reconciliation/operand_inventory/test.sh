#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$dir/"
    "${KAMOTSU:-kamotsu}" --package "$dir" build >&2
    checker=$dir/target/debug/operand_inventory
else
    checker=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$dir"
jq -cnf "$here/corpus.jq" > corpus
for name in reports sites shapes named anonymous dimensions; do
    jq -c ".$name" corpus > "$name"
done
run() {
    "$checker" reports sites shapes named anonymous dimensions
}
run > actual
# Digest of every ordered row and family from the independent reader.
test "$(shasum -a 256 actual | cut -d' ' -f1)" = da6b46c2891c88ed7f18a217d430eb25d578c133f0a95fe0dae4007f44c45b88
while read -r name edit; do
    mv "$name" original
    jq -c "$edit" original > "$name"
    if run > refused 2> reason || [ -s refused ]; then
        echo "accepted $name $edit" >&2
        exit 1
    fi
    grep -qx 'invalid operand inventory' reason
    mv original "$name"
done < "$here/edits.txt"

# Reordering either lookup table leaves the caller order untouched.
jq -c 'to_entries|reverse|from_entries' sites > changed
mv changed sites
jq -c '.d0000 |= reverse' anonymous > changed
mv changed anonymous
run > reordered
cmp actual reordered
echo 'Matched 5,848 open positions in 2,901 calls, subtracted 195 dimensions and checked 29 refusals.'
