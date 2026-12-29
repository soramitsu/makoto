#!/bin/sh
# The statement counts and ordered digests come from independent exports.
# Check the exact open IDs, including their order within each root.
set -eu
export LC_ALL=C
if [ "$#" != 4 ]; then
    echo 'usage: source-legacy-coverage-test.sh DERIVE VERIFY_LIBRARIES EXTRACTED_KIT VERSION' >&2
    exit 2
fi
d=$1
kit=$3
version=$4
case "$version" in
    31|32|33|34|35|36|37|38|39|40|41|42|43|44|45|46|47|48|49|50|51|52|53|54|55|56|57|58|59|60|61|62|63|64|65|66|67|68|69|70|71) ;;
    *) exit 2 ;;
esac
"$2" "$kit"
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
pins=$here/source-pinned
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-legacy-coverage.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
total=0
opened=0
closed=0
seen=0
: > "$work/checked"
while read -r name lock digest count bytes; do
    printf 'makoto-seed/1 %s\n' "$lock" | cmp - "$kit/locks/$name"
    printf 'makoto-source-archive/%d archive-coverage-v%d %s %s %s\n' \
        "$version" "$((137 + 2*version))" "$lock" "$digest" "$count" > "$work/pin"
    rc=0
    "$d" "source-archive-v$version" "$kit/libraries/$name" "$work/pin" > "$work/report" || rc=$?
    awk -v root="$name" -v v="$version" '$1==root && (!$2 || $2>v) {print "open " $3}' \
        "$pins/legacy-open.tsv" > "$work/expected"
    awk '$1=="open"' "$work/report" > "$work/actual"
    if ! cmp "$work/expected" "$work/actual"; then
        echo "Changed open IDs for $name" >&2
        diff -u "$work/expected" "$work/actual" >&2 || :
        exit 1
    fi
    remaining=$(awk 'END{print NR}' "$work/expected")
    if [ "$remaining" = 0 ]; then
        test "$rc" = 0
        closed=$((closed+1))
    else
        test "$rc" = 3
    fi
    grep -q "^total $count .* open $remaining$" "$work/report"
    awk -v root="$name" '$1==root' "$pins/legacy-open.tsv" >> "$work/checked"
    total=$((total+count))
    opened=$((opened+remaining))
    seen=$((seen+1))
done < "$pins/legacy-archives.tsv"
cmp "$pins/legacy-open.tsv" "$work/checked"
test "$seen" = 40
test "$total" = 21246
echo "Archive $version established $((total-opened))/$total statements, with $opened open and $closed/$seen complete roots."
