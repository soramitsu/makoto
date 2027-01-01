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

# The members fill the archive exactly, and the first is the source list.
sed -n '1,/^$/p' "$tmp/one" | sed '$d' > "$tmp/members"
sum=$(awk '{ n += $2 } END { print n }' "$tmp/members")
[ "$(($(wc -c < "$tmp/members") + 1 + sum))" -eq "$(($(wc -c < "$tmp/one")))" ] || fail "the sizes do not fill the archive"
first=$(sed -n 1p "$tmp/members")
[ "${first% *}" = inventory.json ] || fail "the first member is $first"
sed 's/^\([0-9a-f]*\)  \(.*\)$/["\2","\1"]/' "$tmp/list" | paste -s -d, - | tr -d '\n' > "$tmp/items"
{ printf '['; cat "$tmp/items"; printf ']'; } > "$tmp/expected"
tail -c "+$(($(wc -c < "$tmp/members") + 2))" "$tmp/one" | head -c "${first#* }" | cmp - "$tmp/expected" || fail "the archive has another source list"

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
