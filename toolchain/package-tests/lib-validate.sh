# The validator of Core programs, the program of toolchain/validate.
# shellcheck shell=sh
# shellcheck disable=SC2154
. "$here/lib.sh"
validator() {
    core_std="bytes decimal json sha256 byte_writer little_endian hex json_value json_string utf8 json_object json_text byte_index file_args file_buffer file_snapshot path fs"
    core_modules="toolchain/core/wire toolchain/core/declarations toolchain/core/execution toolchain/core/specs
    toolchain/image/image toolchain/image/core_ids toolchain/image/core_types"
    for core_name in print diag types spec flow profile body records graph items; do core_modules="$core_modules toolchain/validate/val_$core_name"; done
    # The names have no blanks. A slow validator is enough for these programs.
    # shellcheck disable=SC2086
    OPTIMIZE=-O0 make_kept core-check sh toolchain/build-tool.sh "$seed" toolchain/validate/main.mkt "$keep/core-check" --std "$core_std" -- $core_modules
}
