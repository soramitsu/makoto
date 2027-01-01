#!/bin/sh
# Build the package tool.
#   build.sh COMPILER NEW_PROGRAM [STAGES]
# COMPILER is makoto-seed or makoto-checked. The program carries the runtime
# and the inventory of every source of the toolchain: its own, those of the
# programs that it starts and those of the compiler. The digest of this
# inventory names the build in locks, evidence and certificates.
# STAGES is the directory with the programs that it starts. The program
# carries their SHA-256 and starts no other ones. Without STAGES it starts
# none.
set -eu
if [ "$#" -ne 2 ] && [ "$#" -ne 3 ]; then echo "usage: build.sh COMPILER NEW_PROGRAM [STAGES]" >&2; exit 2; fi
root=$(CDPATH='' cd "$(dirname "$0")/../.." && pwd -P)
compiler=$(CDPATH='' cd "$(dirname "$1")" && pwd -P)/$(basename "$1")
out=$(CDPATH='' cd "$(dirname "$2")" && pwd -P)/$(basename "$2")
stages=
if [ "$#" = 3 ]; then stages=$(CDPATH='' cd "$3" && pwd -P); fi
cd "$root"
std="binary64 byte_index byte_writer bytes decimal directory file_args file_buffer file_snapshot float_shortest
    fs git_tree hex json json_object json_order json_string json_text json_value little_endian path sha256 unicode utf8"
modules="toolchain/source-pinned/ed25519_dalek/src/ed25519_dalek toolchain/source-pinned/curve25519_dalek/src/edwards
    toolchain/source-pinned/ed25519/src/ed25519 toolchain/norito-pinned/sha2/src/sha512"
add() { # DIRECTORY PREFIX NAME ...
    prefix=toolchain/$1/$2
    shift 2
    for name do modules="$modules $prefix$name"; done
}
add core '' wire declarations execution specs
add image '' image core_ids core_types
add base '' diag
add syntax syn_ unicode codes ast lex check parse profile debug format utf8 scan
add validate val_ print diag types spec flow profile body records graph items
add front fr_ codes state big core body flow init calls gate derives fnvalues load env sema declare checks value \
    pat spec exec_val exec_synth exec_match exec_loans exec exec_drops exec_alloc bodies items records final \
    intrinsics facts program review package strict
add certify cert_ text names value toml digest semver codes schema report manifest files sources policy lock \
    number json inventory evidence verdict ofuda compare
add sources src_ toml object git strict lock index catalog graph solve fetch control
add cgen cg_ text files core types memo unit walk profile
add recipe rc_ target archive base screen units host provider macos elf linux pe win_services win_provider win_tools windows native kept
add lean ln_ process measure toolchain
add wasm wasm_ vec fault num module body fuel load exec run generator files
add prove pv_ pretty
add commands cmd_ lessons report record replace frozen graph help flags why bundle sources needs settings inputs \
    review update history tools approval plan workspace new codes fmt generate
add interp int_ big body code eval heap options sched state types world builtin exec run admit
add release rel_ log core package profile assemble review admit assure artifact windows publish verify release
add learn '' learn_command big/observations big/inspect_output big/saved_search
add learn/minimize_command lmin_ options command
add driver dr_ table stage load prove native_judge native strict bounds tool speed build release verify audit explain run makotoc \
    compat_surface compat_delta compat_facts compat_cert compat_decide compat
add learn/big '' domain quotient index
add learn/evaluate_command leval_ types json cells file rows table options pure layout execute report command
add learn/package lpkg_ snapshot publish scratch
add learn '' general/distinct extrema/heap
add learn/exact '' sampler options features models ratio interval linear minimax basis compact fitting cuts segments \
    planes planes_tree search lex_request lex_formula lex_division lex_result lex_render lex_columns \
    lex_miss lex_partition lex_observed lex_samples lex_examples lex_select lex_coverage lex_probe \
    lex_heads lex_empirical lex_summary lex_report lex_verify lex_package lex_plan lex_publish lex_driver lex_standalone
tmp=$(mktemp -d "${TMPDIR:-/tmp}/kamotsu-build.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
. toolchain/learn/training/modules.sh
add learn/exact '' lex_decl refine lex_draw lex_collect lex_queries lex_adaptive
add learn/exact_command lexisting_ tree draft samples proof trial report command
add learn/wide_command lwide_ layout
add learn/training ltrain_ route dispatch
add learn '' point history pool
add learn/benchmark_command lbench_ abi bands paired tune
add learn/refine_command lref_ neighbors search native payload plain paths guards pairs shared slots schedules \
    repairs refine command
training_module bit_tree/forest bit_forest
training_module refine_command/lref_fit lref_fit forest=bit_forest
add learn/compare_command lcmp_ command
add driver dr_ main

# Every program names its own sources to the same script that builds it.
export MAKOTO_TOOL_SOURCES="$tmp/sources"
# The module paths have no spaces.
# shellcheck disable=SC2086
training_build "$compiler" toolchain/commands/main.mkt "$tmp/none" --host --std "$std" -- $modules
for part in prove cgen interp lint harness; do
    sh "toolchain/$part/build.sh" "$compiler" "$tmp/none"
    echo "toolchain/$part/build.sh"
done > "$tmp/scripts"
sh toolchain/cgen/build.sh "$compiler" "$tmp/none" metal
sh toolchain/commands/makotoc.sh "$compiler" "$tmp/none"
echo toolchain/commands/makotoc.sh >> "$tmp/scripts"
sh toolchain/driver/dr_compat_build.sh "$compiler" "$tmp/none"
echo toolchain/driver/dr_compat_build.sh >> "$tmp/scripts"
sh toolchain/learn/minimize_command/build.sh "$compiler" "$tmp/none"
unset MAKOTO_TOOL_SOURCES
{
    training_sources "$tmp/sources"
    cat "$tmp/scripts"
    echo toolchain/learn/training/modules.sh
    for path in toolchain/src/*.mkt toolchain/seed.c.gz toolchain/input.sh toolchain/build-tool.sh \
        toolchain/commands/build.sh toolchain/driver/build.sh toolchain/recipe/archive.sh toolchain/host/host.h toolchain/host/host_windows.h \
        toolchain/host/windows/cc toolchain/host/windows/*.[ch] toolchain/host/windows/sys/*.h \
        toolchain/host/bind.sh formal/lean/audit/NativeProof/scalar_sources/fixture/core.json; do echo "$path"; done
} | LC_ALL=C sort -u > "$tmp/all"
hash() { if command -v sha256sum >/dev/null 2>&1; then sha256sum < "$1"; else shasum -a 256 < "$1"; fi | cut -c1-64; }
set --
if [ -n "$stages" ]; then
    for path in "$stages"/*; do
        name=${path##*/}
        echo "${name%.exe} $(hash "$path")"
    done > "$tmp/stages"
    set -- --stages "$tmp/stages"
fi
while read -r path; do set -- "$@" "$path"; done < "$tmp/all"
sh toolchain/recipe/archive.sh "$tmp/archive" "$@"
# The module paths have no spaces.
# shellcheck disable=SC2086
training_build "$compiler" toolchain/commands/main.mkt "$out" --std "$std" --embed "$tmp/archive" -- $modules
