#!/bin/sh
# Reproduce the checked-in Makoto source table using a clean seed.
set -eu
seed=${1:-target/toolchain/makoto-seed}
here=$(CDPATH='' cd "$(dirname "$0")/.." && pwd)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-embed.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cp "$here/maintainer/standard-source.mkt" "$tmp/main.mkt"
cp "$here/tools/files.mkt" "$here/tools/files.spec.mkt" "$tmp/"
sh "$here/input.sh" "$tmp" files > "$tmp/input"
"$seed" < "$tmp/input" > "$tmp/main.c"
"${CC:-cc}" -std=c11 -Werror=return-type "$tmp/main.c" -o "$tmp/emit"
"$tmp/emit" binary64 bytes csv decimal float_parse json mt19937 sha256 bench binary_io little_endian env string path fs json_text statistics uint bigint net collections json_string leb128 shell_words utf8 byte_fields byte_index byte_writer hex source_text cmp bit_text json_value big_bits big_endian bit_fields byte_pool byte_ranges c_tokens cartesian cnf coff csv_record decimal_field diagnostics directory file_args file_buffer file_manifest file_snapshot file_tree fixed_width float_shortest float_text frequency git_tree graph integer integer_interval integer_literal integer_vector json_array json_edit json_groups json_lines json_members json_object json_order json_pointer json_pool lean_reports lean_tokens line_diff makoto_artifact makoto_digest permutation random_seed ratio rust_tokens sha256_ranges sha512 shake256 signed_decimal source_tokens source_tree symbolic_bytes template u64_set unicode ustar xorshift64 zip byte_pattern json_numbers json_diff word_search json_filter json_file json_matrix lean_sources symbolic_bits crc64_xz arm64_encoding affine_bits arm64_flags bdd binary_conversion core_body core_sites index_rows json_display macho partial_bits byte_map core_abi core_ranges duration_text arm64_store > "$tmp/standard.mkt"
case ${2:-check} in
    check) cmp "$tmp/standard.mkt" "$here/tools/standard.mkt" ;;
    write) cp "$tmp/standard.mkt" "$here/tools/standard.mkt" ;;
    *) exit 2 ;;
esac
