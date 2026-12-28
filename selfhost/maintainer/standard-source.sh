#!/bin/sh
# Reproduce the checked-in Makoto source table using a clean seed.
set -eu
seed=${1:-target/selfhost/makoto-seed}
here=$(CDPATH='' cd "$(dirname "$0")/.." && pwd)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-embed.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cp "$here/maintainer/standard-source.mkt" "$tmp/main.mkt"
cp "$here/tools/files.mkt" "$here/tools/files.spec.mkt" "$tmp/"
sh "$here/input.sh" "$tmp" files > "$tmp/input"
"$seed" < "$tmp/input" > "$tmp/main.c"
"${CC:-cc}" -std=c11 -Werror=return-type "$tmp/main.c" -o "$tmp/emit"
"$tmp/emit" binary64 bytes csv decimal float_parse json mt19937 sha256 bench binary_io little_endian env string path fs json_text statistics uint bigint net collections json_string leb128 shell_words utf8 byte_fields byte_index byte_writer hex source_text cmp bit_text json_value > "$tmp/standard.mkt"
case ${2:-check} in
    check) cmp "$tmp/standard.mkt" "$here/tools/standard.mkt" ;;
    write) cp "$tmp/standard.mkt" "$here/tools/standard.mkt" ;;
    *) exit 2 ;;
esac
