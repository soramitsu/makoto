#!/bin/sh
# Build the test program of dr_table and compare it with stored answers.
# usage: dr_table_check.sh [COMPILER]   (default target/toolchain/makoto-seed)
set -eu
root=$(CDPATH='' cd "$(dirname "$0")/../.." && pwd -P)
cd "$root"
compiler=${1:-target/toolchain/makoto-seed}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/table-build.XXXXXXXX")
tmp=$(CDPATH='' cd "$tmp" && pwd -P)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM

modules="toolchain/base/diag toolchain/recipe/rc_target toolchain/recipe/rc_archive toolchain/driver/dr_table
    toolchain/source-pinned/ed25519_dalek/src/ed25519_dalek toolchain/source-pinned/curve25519_dalek/src/edwards toolchain/source-pinned/ed25519/src/ed25519
    toolchain/norito-pinned/sha2/src/sha512"
add() { # DIRECTORY PREFIX NAME ...
    from=$1 head=$2
    shift 2
    for name do modules="$modules toolchain/$from/$head$name"; done
}
add core '' wire declarations execution specs
add image '' image core_ids core_types
add syntax syn_ unicode codes ast lex check parse profile debug
add validate val_ print diag types spec flow profile body records graph items
add front fr_ codes state big core body flow init calls gate derives fnvalues load env sema declare checks value pat spec \
    exec_val exec_synth exec_match exec_loans exec exec_drops exec_alloc bodies items records final intrinsics facts program \
    package review
add certify cert_ codes digest files inventory json manifest names number policy report schema semver sources text toml value
add sources src_ toml object git strict lock graph control
add commands cmd_ report lessons record replace graph needs
add release rel_ log package review
# The module paths have no blanks.
# shellcheck disable=SC2086
sh toolchain/build-tool.sh "$compiler" toolchain/driver/dr_table_main.mkt "$tmp/dr_table" --host \
    --std "bytes decimal json sha256 byte_writer little_endian hex json_value json_string utf8 json_object json_text byte_index
        file_args file_buffer file_snapshot path fs binary64 float_shortest directory unicode git_tree" -- $modules
sh toolchain/driver/dr_table_cases.sh "$tmp/dr_table"
