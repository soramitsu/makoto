#!/bin/sh
# Check the archive of carried files and the source list that names a build.
#   archive-check.sh
set -eu
root=$(CDPATH='' cd "$(dirname "$0")/../.." && pwd -P)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/archive-check.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
export LC_ALL=C
fail() { echo "archive-check.sh: $*" >&2; exit 1; }
archive() { sh "$root/toolchain/recipe/archive.sh" "$@"; }
hash() { if command -v sha256sum >/dev/null 2>&1; then sha256sum < "$1"; else shasum -a 256 < "$1"; fi | cut -c1-64; }
# The line of the source list for each path below DIRECTORY on standard input.
lines() { # DIRECTORY
    (cd "$1" && if command -v sha256sum >/dev/null 2>&1; then xargs sha256sum; else xargs shasum -a 256; fi) |
        sed 's/^\([0-9a-f]*\) [ *]/\1  /'
}

# Neither the order nor a repetition nor the current directory changes a byte.
main=toolchain/recipe/main.mkt
other=toolchain/recipe/rc_base.mkt
(export MAKOTO_INVENTORY="$tmp/list"; archive "$tmp/one" "$main" "$other")
(cd "$tmp" && archive two "$other" "$main" "$other")
cmp "$tmp/one" "$tmp/two" || fail "the order of the sources changes the archive"
archive "$tmp/fewer" "$main"
if cmp -s "$tmp/one" "$tmp/fewer"; then fail "a missing source leaves the archive as it is"; fi

# Every line is the hash of a file of the repository, sorted by its path.
cut -c67- "$tmp/list" > "$tmp/paths"
sort -u "$tmp/paths" | cmp - "$tmp/paths" || fail "the source list is not sorted"
[ "$(wc -l < "$tmp/paths")" -gt 20 ] || fail "the source list is too short"
if grep -E '^/|\.\.' "$tmp/paths"; then fail "a path is not one of the repository"; fi
for path in "$main" "$other" toolchain/lean/ln_base.mkt formal/lean/Makoto/Prelude.lean std/intrinsics.spec.mkt; do
    grep -qx "$(hash "$root/$path")  $path" "$tmp/list" || fail "no true line for $path"
done

# It has every file of the standard library and of formal/ that the program
# reads, and no other file of these directories. From the two tests of
# tests/toolchain_inventory.rs in crates/kamotsu.
(
    cd "$root"
    for part in std std/text/src std/collections/src std/uint/src std/bigint/src; do find "$part" ! -path "$part" -prune -type f -name '*.mkt'; done
    find formal/lean/Makoto -type f -name '*.lean'
    find formal/saniwa -name .lake -prune -o -type f ! -name ScreenTest.lean -print
) | sort > "$tmp/inputs"
for path in std/intrinsics.spec.mkt std/text/src/string.mkt formal/lean/Makoto/Prelude.lean formal/saniwa/Replay.lean \
    formal/saniwa/lakefile.toml formal/saniwa/lake-manifest.json formal/saniwa/lean-toolchain; do
    grep -qx "$path" "$tmp/inputs" || fail "$path is missing"
done
lines "$root" < "$tmp/inputs" > "$tmp/true"
grep -E '^[0-9a-f]{64}  (std|formal)/' "$tmp/list" | cmp - "$tmp/true" || fail "the source list does not have every file of std/ and formal/"

# The members fill the archive exactly, and the first is the source list.
sed -n '1,/^$/p' "$tmp/one" | sed '$d' > "$tmp/members"
sum=$(awk '{ n += $2 } END { print n }' "$tmp/members")
[ "$(($(wc -c < "$tmp/members") + 1 + sum))" -eq "$(($(wc -c < "$tmp/one")))" ] || fail "the sizes do not fill the archive"
first=$(sed -n 1p "$tmp/members")
[ "${first% *}" = inventory.json ] || fail "the first member is $first"
sed 's/^\([0-9a-f]*\)  \(.*\)$/["\2","\1"]/' "$tmp/list" | paste -s -d, - | tr -d '\n' > "$tmp/items"
{ printf '['; cat "$tmp/items"; printf ']'; } > "$tmp/expected"
tail -c "+$(($(wc -c < "$tmp/members") + 2))" "$tmp/one" | head -c "${first#* }" | cmp - "$tmp/expected" || fail "the archive has another source list"

# It carries the bytes of these files. The members are in the order of their
# names, so those of std/ and those of lean/ each follow one another.
awk '{ n = split($0, part, "/"); print (part[1] == "std" ? "std/" part[n] : part[2] == "lean" ? substr($0, 8) : "lean/" substr($0, 8)), $0 }' "$tmp/inputs" > "$tmp/names"
for path in ln_base.mkt ln_toolchain.mkt producer.sb; do echo "lean/$path toolchain/lean/$path"; done >> "$tmp/names"
sort "$tmp/names" > "$tmp/named"
for part in lean std; do
    sed -n "s#^\($part/[^ ]*\) [0-9]*\$#\1#p" "$tmp/members" > "$tmp/$part.members"
    grep "^$part/" "$tmp/named" | cut -d' ' -f1 | cmp - "$tmp/$part.members" || fail "other files are carried below $part/"
    from=$(awk -v part="$part/" 'index($1, part) == 1 { exit } { n += $2 } END { print n }' "$tmp/members")
    size=$(awk -v part="$part/" 'index($1, part) == 1 { n += $2 } END { print n }' "$tmp/members")
    grep "^$part/" "$tmp/named" | cut -d' ' -f2 | (cd "$root" && xargs cat) > "$tmp/bytes"
    tail -c "+$(($(wc -c < "$tmp/members") + 2 + from))" "$tmp/one" | head -c "$size" | cmp - "$tmp/bytes" || fail "other bytes are carried below $part/"
done

# A changed file has another line and a missing one has none, and nothing
# else changes.
mkdir "$tmp/copy"
(cd "$root" && tar -cf - -T "$tmp/paths" toolchain/recipe/archive.sh) | (cd "$tmp/copy" && tar -xf -)
printf '%s\n' formal/lean/Makoto/Prelude.lean formal/saniwa/lake-manifest.json formal/saniwa/lean-toolchain \
    std/bytes.mkt std/intrinsics.spec.mkt std/text/src/string.mkt > "$tmp/edits"
while read -r path; do echo >> "$tmp/copy/$path"; done < "$tmp/edits"
lines "$tmp/copy" < "$tmp/edits" > "$tmp/changed"
rm "$tmp/copy/std/path.mkt" "$tmp/copy/formal/saniwa/Saniwa/Wire.lean"
MAKOTO_INVENTORY="$tmp/other" sh "$tmp/copy/toolchain/recipe/archive.sh" "$tmp/changes" "$main" "$other"
{ grep -vxFf "$tmp/list" "$tmp/other" || :; } | cmp - "$tmp/changed" || fail "a changed file is not noticed"
{ cut -c67- "$tmp/other"; echo std/path.mkt; echo formal/saniwa/Saniwa/Wire.lean; } | sort | cmp - "$tmp/paths" || fail "a missing file is not noticed"

# A sparse checkout is not taken for one with fewer files.
for folder in formal/lean/Makoto formal/saniwa crates/makoto-cgen/vendor/mimalloc; do
    mv "$tmp/copy/$folder" "$tmp/away"
    if sh "$tmp/copy/toolchain/recipe/archive.sh" "$tmp/bad" "$main" "$other" > "$tmp/out" 2>&1; then fail "accepted a checkout without $folder"; fi
    grep -q 'no file to carry below' "$tmp/out" || { cat "$tmp/out" >&2; fail "another reason for a checkout without $folder"; }
    [ ! -e "$tmp/bad" ] || fail "left a file for a checkout without $folder"
    mv "$tmp/away" "$tmp/copy/$folder"
done

# The programs that this one starts are a member of their own.
printf 'proof-stage %064d\n' 7 > "$tmp/stages"
archive "$tmp/three" --stages "$tmp/stages" "$main" "$other"
grep -a -q "^stages $(($(wc -c < "$tmp/stages")))\$" "$tmp/three" || fail "no member for the programs"

# Refused without a file.
refused() { # SOURCE WORDS
    if archive "$tmp/bad" "$main" "$1" > "$tmp/out" 2>&1; then fail "accepted $1"; fi
    grep -q "$2" "$tmp/out" || { cat "$tmp/out" >&2; fail "another reason for $1"; }
    [ ! -e "$tmp/bad" ] || fail "left a file for $1"
}
refused "$root/$other" 'not a source'
refused toolchain/recipe/../recipe/rc_base.mkt 'not a source'
refused ./toolchain/recipe/rc_base.mkt 'not a source'
refused toolchain//recipe/rc_base.mkt 'not a source'
refused toolchain/certify/tests/lock.mkt 'not a source'
refused toolchain/recipe/rc_elf_test.mkt 'not a source'
refused toolchain/recipe/absent.mkt 'missing'
if archive "$tmp/one" "$main" 2>/dev/null; then fail "replaced an archive"; fi
echo "The archive names $(wc -l < "$tmp/paths" | tr -d ' ') sources and carries $(wc -l < "$tmp/members" | tr -d ' ') members, and eight wrong calls are refused."
