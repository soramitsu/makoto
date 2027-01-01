#!/bin/sh
# Build `kamotsu learn` with only the exact models of an existing module and
# the evaluation of what it writes.
#   package_build.sh COMPILER NEW_DIRECTORY STAGES
# STAGES has the programs that `kamotsu` starts, libexec/makoto of an
# installation. NEW_DIRECTORY gets bin/learn-exact and a copy of them.
set -eu
if [ "$#" != 3 ]; then echo "usage: package_build.sh COMPILER NEW_DIRECTORY STAGES" >&2; exit 2; fi
root=$(CDPATH='' cd "$(dirname "$0")/../../.." && pwd -P)
compiler=$(CDPATH='' cd "$(dirname "$1")" && pwd -P)/$(basename "$1")
stages=$(CDPATH='' cd "$3" && pwd -P)
mkdir "$2"
out=$(CDPATH='' cd "$2" && pwd -P)
cd "$root"
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-exact.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
modules=
add() { # DIRECTORY PREFIX NAME ...
    prefix=toolchain/$1/$2
    shift 2
    for name do modules="$modules $prefix$name"; done
}
add core '' wire declarations execution specs
add image '' image core_ids core_types
add base '' diag
add syntax syn_ unicode codes ast lex check parse profile debug utf8
add validate val_ print diag types spec flow profile body records graph items
add front fr_ codes state big core body flow init calls gate derives fnvalues load env sema declare checks value pat \
    spec exec_val exec_synth exec_match exec_loans exec exec_drops exec_alloc bodies items records final intrinsics \
    facts program review package strict
add certify cert_ text names value toml digest semver codes schema report manifest files sources policy lock number \
    json inventory evidence verdict ofuda
add sources src_ toml object git strict lock graph control
add recipe rc_ target archive base units host provider macos linux pe win_services win_provider win_tools windows \
    native kept
add lean ln_ process measure toolchain
add wasm wasm_ vec fault num module body fuel load exec run generator
add prove pv_ pretty
add commands cmd_ lessons report record replace graph help flags needs settings inputs history tools approval \
    generate
add interp int_ big body code eval heap sched state types world builtin exec run admit
add release rel_ log core package profile assemble review
add driver dr_ table stage load prove tool build explain
add learn/big '' domain quotient
add learn/evaluate_command leval_ types json cells file rows table options pure layout execute report command
add learn/package lpkg_ snapshot publish scratch
add learn/general '' distinct
add learn/extrema '' heap
add learn/exact '' sampler options features models ratio interval linear minimax basis compact fitting cuts segments \
    planes planes_tree search lex_request lex_formula lex_division lex_result lex_render lex_columns lex_miss \
    lex_partition lex_observed lex_samples lex_examples lex_select lex_coverage lex_probe lex_heads lex_empirical \
    lex_summary lex_report lex_verify lex_package lex_plan lex_publish lex_driver lex_standalone
add interp int_ normal model
add learn/compare_command lcmp_ model
add learn/exact '' lex_signature lex_decl refine lex_draw lex_anchors lex_oracle lex_collect lex_queries \
    lex_adaptive
add learn/exact_command lexisting_ tree draft samples proof trial report command
hash() { if command -v sha256sum >/dev/null 2>&1; then sha256sum < "$1"; else shasum -a 256 < "$1"; fi | cut -c1-64; }
main=toolchain/learn/exact_command/package_main.mkt
mkdir "$out/bin" "$out/libexec"
cp -R "$stages" "$out/libexec/makoto"
for path in "$out/libexec/makoto"/*; do echo "${path##*/} $(hash "$path")"; done > "$tmp/stages"
sh toolchain/recipe/archive.sh "$tmp/archive" --stages "$tmp/stages" "$main"
# The module names have no spaces.
# shellcheck disable=SC2086
sh toolchain/build-tool.sh "$compiler" "$main" "$out/bin/learn-exact" --embed "$tmp/archive" \
    --std "binary64 byte_index byte_pool byte_writer bytes decimal directory file_buffer file_snapshot float_shortest fs git_tree hex json json_string little_endian path sha256 unicode utf8" -- $modules
