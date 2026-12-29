#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    checker="$work/target/debug/ordered_sites"
else
    checker=$1
fi
cd "$work"
jq -cnf "$here/corpus.jq" > corpus
for name in calls programs locations traces gates forms sites; do
    jq -c ".$name" corpus > "$name"
done
check_sites() {
    "$checker" calls programs locations traces gates forms sites "$here/OrderedSites.lean.in"
}
check_sites > actual
# Serialized labels, gate/program pairs, IT reads and complete original Lean source.
test "$(shasum -a 256 actual | cut -d' ' -f1)" = 6275df3bdcd3c9a830bcb2892a4e5237b0fbdaf3afeaffce3af74047d0af4440
while read -r name edit; do
    mv "$name" original
    jq -c "$edit" original > "$name"
    if check_sites > refused 2> reason; then
        echo "accepted $name $edit" >&2
        exit 1
    fi
    test ! -s refused
    grep -qx 'invalid ordered sites' reason
    mv original "$name"
done < "$here/edits.txt"
echo "Matched 11,235 ordered sites, 4,821 gate/program pairs and 24 IT reads"

# The original entry checker supplied the digest. Exercise the full
# families separately from the site fixture, including duplicate locals.
jq -cnf "$here/entry.jq" > corpus
for name in calls programs gates forms sites uses bindings locals carry replies; do
    jq -c ".$name" corpus > "$name"
done
check_entry() {
    "$checker" --entry calls programs gates forms sites uses bindings locals carry replies
}
check_entry > actual
test "$(shasum -a 256 actual | cut -d' ' -f1)" = 409d77d80a635f59962e09142b9f5cb40d711008cc7139d06e936168c709978b
while read -r name edit; do
    mv "$name" original
    jq -c "$edit" original > "$name"
    if check_entry > refused 2> reason; then
        echo "accepted $name $edit" >&2
        exit 1
    fi
    test ! -s refused
    grep -qx 'invalid ordered sites' reason
    mv original "$name"
done < "$here/entry-edits.txt"
echo "Matched 584 write arguments, 5 vector reads, 1,078 conditional calls and 46 local reads"
