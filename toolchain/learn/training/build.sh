#!/bin/sh
# Build the training command with its package and proof stages.
#   build.sh COMPILER NEW_DIRECTORY STAGES
# STAGES is libexec/makoto of the installation to test. NEW_DIRECTORY
# receives bin/kamotsu and private copies of those programs.
set -eu
if [ "$#" != 3 ]; then echo "usage: build.sh COMPILER NEW_DIRECTORY STAGES" >&2; exit 2; fi
root=$(CDPATH='' cd "$(dirname "$0")/../../.." && pwd -P)
compiler=$(CDPATH='' cd "$(dirname "$1")" && pwd -P)/$(basename "$1")
stages=$(CDPATH='' cd "$3" && pwd -P)
mkdir "$2"
out=$(CDPATH='' cd "$2" && pwd -P)
cd "$root"
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-training.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
modules="toolchain/source-pinned/ed25519_dalek/src/ed25519_dalek toolchain/source-pinned/curve25519_dalek/src/edwards
    toolchain/source-pinned/ed25519/src/ed25519 toolchain/norito-pinned/sha2/src/sha512"
add() { # DIRECTORY PREFIX NAME ...
    prefix=toolchain/$1/$2
    shift 2
    for name do modules="$modules $prefix$name"; done
}
add certify cert_ text value names toml codes schema semver report manifest files sources digest policy number json \
    lock inventory ofuda verdict
add base '' diag
add sources src_ toml object strict lock git graph control index solve fetch
add commands cmd_ record replace flags lessons report help graph needs inputs tools history approval generate bundle \
    settings
add recipe rc_ archive base target pe win_services units host provider screen macos elf linux win_tools win_provider \
    windows native kept
add image '' core_ids image core_types
add core '' wire declarations specs execution
add syntax syn_ ast codes unicode lex check parse debug profile format
add cgen cg_ text files core types walk memo unit profile
add lean ln_ process measure toolchain
add front fr_ codes state core init calls env flow big fnvalues derives gate load sema facts body value pat spec \
    checks exec_val exec_match exec_synth exec_loans exec exec_drops exec_alloc bodies items declare final records \
    intrinsics program package strict review
add validate val_ print diag types graph spec flow profile body records items
add wasm wasm_ fault vec num module body exec fuel load run generator files
add release rel_ log review package profile core assemble windows
add driver dr_ table load stage prove tool speed build
add learn/evaluate_command leval_ pure json types options
add prove pv_ pretty
add interp int_ big heap types code eval body sched world state builtin exec run admit
add learn/package lpkg_ snapshot publish
add learn/big '' domain
hash() { if command -v sha256sum >/dev/null 2>&1; then sha256sum < "$1"; else shasum -a 256 < "$1"; fi | cut -c1-64; }
main=toolchain/learn/training/training_main.mkt
std="binary64 byte_index byte_writer bytes decimal directory file_args file_buffer file_snapshot float_shortest
    fs git_tree hex json json_object json_order json_string json_text json_value little_endian path sha256 unicode utf8"
add syntax syn_ utf8
add learn '' general/distinct extrema/heap big/quotient
add learn/evaluate_command leval_ cells file rows table layout execute
add learn/exact '' sampler options features models ratio interval linear minimax basis compact fitting cuts segments \
    planes planes_tree search lex_formula lex_division lex_result lex_render lex_miss lex_heads
. toolchain/learn/training/modules.sh
# Include every selected source and companion in the identity of this driver.
(
    export MAKOTO_TOOL_SOURCES="$tmp/selected"
    # shellcheck disable=SC2086
    training_build "$compiler" "$main" "$tmp/none" --host --std "$std" -- $modules
)
training_sources "$tmp/selected" >> "${MAKOTO_TOOL_SOURCES:-$tmp/sources}"
if [ -n "${MAKOTO_TOOL_SOURCES:-}" ]; then exit 0; fi
mkdir "$out/bin" "$out/libexec"
cp -R "$stages" "$out/libexec/makoto"
for path in "$out/libexec/makoto"/*; do echo "${path##*/} $(hash "$path")"; done > "$tmp/stages"
set -- toolchain/learn/training/build.sh toolchain/learn/training/modules.sh \
    toolchain/build-tool.sh toolchain/input.sh toolchain/recipe/archive.sh \
    toolchain/host/bind.sh toolchain/host/host.h
while read -r path; do set -- "$@" "$path"; done < "$tmp/sources"
sh toolchain/recipe/archive.sh "$tmp/archive" --stages "$tmp/stages" "$@"
# The module names have no spaces.
# shellcheck disable=SC2086
training_build "$compiler" "$main" "$out/bin/kamotsu" --embed "$tmp/archive" --std "$std" -- $modules
