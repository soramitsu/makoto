#!/bin/sh
# Resolve the formal observers against the checked-out standard library.
# Leave the installed seed's embedded sources and qualification pins intact.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
root=$(CDPATH='' cd "$here/../.." && pwd)
build=build-checked-locked
if [ "${1:-}" = --ordinary ]; then
    build=build-locked
    shift
fi
if [ "$#" != 3 ]; then
    echo "usage: $0 --prepare SEED_OR_snapshot DRIVER | [--ordinary] DRIVER PACKAGE OUTPUT" >&2
    exit 2
fi
if [ -e "$3" ] || [ -L "$3" ]; then
    echo "refusing to replace $3" >&2
    exit 1
fi
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-observer.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$1" = --prepare ]; then
    seed=$2
    host=$root/selfhost
    if [ "$seed" = snapshot ]; then
        gzip -dc "$host/seed.c.gz" > "$work/seed.c"
        if command -v sha256sum >/dev/null 2>&1; then
            digest=$(sha256sum < "$work/seed.c")
        else
            digest=$(shasum -a 256 < "$work/seed.c")
        fi
        if [ "${digest%% *}" != "$(cat "$host/seed.sha256")" ]; then
            echo 'Bootstrap snapshot digest mismatch.' >&2
            exit 1
        fi
        seed=$work/seed
        "${CC:-cc}" -std=c11 -Werror=return-type -O2 "$work/seed.c" -o "$seed"
    fi
    sh "$host/tools.sh" "$seed" "$work" "$host" --prepare-package
    src=$work/tool-build/package/src
    mkdir "$work/embedding"
    cp "$host/maintainer/standard-source.mkt" "$work/embedding/main.mkt"
    cp "$src/files.mkt" "$src/files.spec.mkt" "$work/embedding/"
    sh "$host/input.sh" "$work/embedding" files > "$work/embed"
    "$seed" < "$work/embed" > "$work/embed.c"
    "${CC:-cc}" -std=c11 -Werror=return-type "$work/embed.c" -o "$work/emit"
    (
        cd "$root"
        "$work/emit" binary64 bytes csv decimal float_parse json mt19937 sha256 \
            cli binary_io little_endian env string path fs json_text statistics uint \
            bigint byte_buffer collections json_string leb128 shell_words utf8 byte_fields \
            byte_index byte_writer hex source_text cmp bit_text json_value big_bits \
            big_endian bit_fields byte_pool byte_ranges c_tokens cartesian cnf coff \
            csv_record decimal_field diagnostics directory file_args file_buffer \
            file_manifest file_snapshot file_tree fixed_width float_shortest float_text \
            frequency git_tree graph integer integer_interval integer_literal integer_vector \
            json_array json_edit json_groups json_lines json_members json_object json_order \
            json_pointer json_pool lean_reports lean_tokens line_diff makoto_artifact \
            makoto_digest permutation cli_options ratio rust_tokens sha256_ranges lean_project \
            shake256 signed_decimal source_tokens source_tree symbolic_bytes template \
            u64_set unicode ustar xorshift64 zip byte_pattern json_numbers json_diff \
            word_search json_filter json_file json_matrix lean_sources symbolic_bits \
            crc64_xz arm64_encoding affine_bits arm64_flags bdd binary_conversion \
            core_body core_sites index_rows json_display macho partial_bits byte_map \
            core_abi core_ranges duration_text arm64_store byte_multimap cnf_builder \
            forward_edges zip_writer source_lines smtlib binary_frames command_options \
            bit_patterns lexical_scope sail_syntax
    ) > "$src/standard.mkt"
    sh "$host/input.sh" "$src" catalog tree resolver standard manifest digest files \
        compiler statements expr storage scan modules symbols tokens number emit lex > "$work/input"
    "$seed" < "$work/input" > "$work/driver.c"
    "${CC:-cc}" -std=c11 -Werror=return-type -O1 "$work/driver.c" -o "$3"
else
    "$1" freeze "$2" "$work/source.lock"
    "$1" "$build" "$2" "$work/source.lock" > "$work/observer.c"
    "${CC:-cc}" -std=c11 -Werror=return-type -fwrapv -fno-strict-aliasing -O1 "$work/observer.c" -o "$3"
fi
