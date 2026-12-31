#!/bin/sh
# Build the programs that read an exported package as Core.
#   core.sh NEW_DIRECTORY [PART ...]
# The parts are makotoc, core-obligations, cases, inspect and identity. All of
# them are built by default. makotoc checks a package and prints its Core
# program, core-obligations lists the goals of a program, cases runs its tests
# and examples, inspect compares the goals with a coverage report and identity
# writes contract models. The part blake3-steps is built only by name. BIN names
# the toolchain directory.
set -eu
[ "$#" -ge 1 ] || { echo "usage: core.sh NEW_DIRECTORY [PART ...]" >&2; exit 2; }
root=$(CDPATH='' cd "$(dirname "$0")/../.." && pwd -P)
absolute() { case $1 in /*) echo "$1" ;; *) echo "$PWD/$1" ;; esac; }
out=$(absolute "$1")
compiler=$(absolute "${BIN:-$root/target/toolchain}")/makoto-seed
shift
[ "$#" -gt 0 ] || set -- makotoc core-obligations cases inspect identity
mkdir -p "$out"
for part do
    if [ -e "$out/$part" ] || [ -L "$out/$part" ]; then echo "core.sh: $out/$part exists" >&2; exit 2; fi
done
cd "$root"
modules() { dir=$1 head=$2; shift 2; for m do printf 'toolchain/%s/%s%s ' "$dir" "$head" "$m"; done; }
standard="bytes decimal json sha256 byte_writer little_endian hex json_value json_string utf8 json_object json_text byte_index file_args file_buffer file_snapshot path fs"
image="$(modules core '' wire declarations execution specs) $(modules image '' image core_ids core_types)"

for part do
    # The module names have no spaces.
    # shellcheck disable=SC2046,SC2086
    case $part in
        makotoc) KEEP="$out" sh toolchain/front/check.sh "$compiler" makotoc ;;
        core-obligations) sh toolchain/build-tool.sh "$compiler" toolchain/obligations/main.mkt "$out/core-obligations" \
            --std "$standard" -- $image toolchain/validate/val_print \
            $(modules obligations ob_ term class names world render spec linked defs state wd same host init place call exec \
                profile ledger items goals report contract closed) toolchain/nativeproof/np_map \
            $(modules interp int_ big body builtin cases code contract eval exec heap model normal run sched state types world) ;;
        cases|blake3-steps)
            main=libraries/studies/cases.mkt
            [ "$part" = cases ] || main=libraries/studies/host-callers/diagnostics/blake3_steps.mkt
            sh toolchain/build-tool.sh "$compiler" "$main" "$out/$part" --std "$standard" -- $image \
            $(modules validate val_ print diag types spec flow profile body records graph items) \
            $(modules interp int_ big heap types code eval sched body world state builtin exec run record report cover \
                options show cases candidate normal model contract admit) ;;
        inspect) sh toolchain/build-tool.sh "$compiler" libraries/studies/host-callers/diagnostics/inspect.mkt "$out/inspect" \
            --std "$standard unicode binary64 float_shortest" -- $image toolchain/base/diag \
            $(modules certify cert_ text names value report codes schema toml policy digest json number ofuda verdict) \
            $(modules release rel_ core package profile assemble) ;;
        identity) sh toolchain/learn/identity/build.sh "$compiler" "$out/identity" ;;
        *) echo "core.sh: unknown part $part" >&2; exit 2 ;;
    esac
done
