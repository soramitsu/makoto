#!/bin/sh
# Write a ZIP archive of files with one fixed time.
#   zip.sh DIRECTORY LIST NEW_ARCHIVE
# LIST has the name of a file below DIRECTORY on each line, in the order of
# the archive. A file that its owner may execute stays so. The content comes
# from gzip, whose format holds the same compressed data and checksum, so the
# same files give the same archive on every system with the same gzip.
set -eu
export LC_ALL=C
[ "$#" -eq 3 ] || { echo "usage: zip.sh DIRECTORY LIST NEW_ARCHIVE" >&2; exit 2; }
[ ! -e "$3" ] || { echo "zip.sh: $3 exists" >&2; exit 2; }
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-zip.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
# Numbers of two and four bytes, the lowest first.
two() { printf "$(printf '\\%03o\\%03o' $(($1 & 255)) $(($1 >> 8 & 255)))"; }
four() { two $(($1 & 65535)); two $(($1 >> 16)); }
size() { wc -c < "$1" | tr -d ' '; }
: > "$tmp/files"
: > "$tmp/index"
count=0
at=0
while IFS= read -r name; do
    file=$1/$name
    [ -f "$file" ] || { echo "zip.sh: no file $name" >&2; exit 1; }
    case $name in ''|/*|*\\*|../*|*/../*) echo "zip.sh: refused the name $name" >&2; exit 1 ;; esac
    [ "$(size "$file")" -lt 2147483648 ] || { echo "zip.sh: $name is too large" >&2; exit 1; }
    # Ten bytes before the data and eight behind it.
    gzip -9n < "$file" > "$tmp/gz"
    packed=$(($(size "$tmp/gz") - 18))
    # Version 2.0, deflate, 1980-01-01 00:00, the checksum and both sizes.
    {
        printf '\024\000\000\000\010\000\000\000\041\000'
        tail -c 8 "$tmp/gz" | head -c 4
        four "$packed"
        tail -c 4 "$tmp/gz"
        two "${#name}"
        two 0
    } > "$tmp/facts"
    {
        printf 'PK\003\004'
        cat "$tmp/facts"
        printf '%s' "$name"
        tail -c +11 "$tmp/gz" | head -c "$packed"
    } >> "$tmp/files"
    mode=33188
    [ ! -x "$file" ] || mode=33261
    {
        # Made on UNIX, so the upper half of the attributes is the mode.
        printf 'PK\001\002\024\003'
        cat "$tmp/facts"
        printf '\000\000\000\000\000\000'
        two 0
        two "$mode"
        four "$at"
        printf '%s' "$name"
    } >> "$tmp/index"
    at=$(size "$tmp/files")
    count=$((count + 1))
done < "$2"
[ "$count" -gt 0 ] && [ "$count" -lt 65535 ] || { echo "zip.sh: $count files" >&2; exit 1; }
{
    cat "$tmp/files" "$tmp/index"
    printf 'PK\005\006\000\000\000\000'
    two "$count"
    two "$count"
    four "$(size "$tmp/index")"
    four "$at"
    two 0
} > "$tmp/zip"
mv "$tmp/zip" "$3"
