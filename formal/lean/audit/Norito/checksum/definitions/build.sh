#!/bin/sh
# Build the program that prints the Lean definitions of a package.
#   build.sh COMPILER NEW_PROGRAM
set -eu
[ "$#" = 2 ] || { echo "usage: build.sh COMPILER NEW_PROGRAM" >&2; exit 2; }
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
case $1 in /*) compiler=$1 ;; *) compiler=$PWD/$1 ;; esac
case $2 in /*) out=$2 ;; *) out=$PWD/$2 ;; esac
cd "$here/../../../../../.."
modules() { dir=$1 head=$2; shift 2; for m do printf 'toolchain/%s/%s%s ' "$dir" "$head" "$m"; done; }
standard="bytes decimal json sha256 byte_writer little_endian hex json_value json_string utf8 json_object json_text
    byte_index file_args file_buffer file_snapshot path fs binary64 float_shortest directory unicode git_tree"
# The front end as toolchain/front/check.sh builds it, then the generator.
# The module names have no spaces.
# shellcheck disable=SC2046,SC2086
sh toolchain/build-tool.sh "$compiler" "$here/main.mkt" "$out" --host --std "$standard" -- \
    $(modules core '' wire declarations execution specs) $(modules image '' image core_ids core_types) toolchain/base/diag \
    $(modules syntax syn_ unicode codes ast lex check parse profile debug) \
    $(modules validate val_ print diag types spec flow profile body records graph items) \
    $(modules front fr_ codes state big core body flow init calls gate derives fnvalues load env sema declare checks value pat \
        spec exec_val exec_synth exec_match exec_loans exec exec_drops exec_alloc bodies items records final intrinsics facts \
        program package strict) \
    $(modules certify cert_ text names value toml digest semver codes schema report manifest files sources policy lock number json inventory) \
    $(modules sources src_ toml object git strict lock index catalog graph solve fetch control) \
    $(modules commands cmd_ report lessons record replace graph generate needs) \
    $(modules recipe rc_ target archive) $(modules wasm wasm_ vec fault num module body fuel load exec run generator files) \
    $(modules obligations ob_ term class names world render spec linked defs state wd same host init place call exec profile \
        ledger items goals report contract closed) \
    toolchain/nativeproof/np_map $(modules interp int_ big body builtin cases code contract eval exec heap model normal run sched state types world)
