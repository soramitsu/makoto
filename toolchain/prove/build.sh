#!/bin/sh
# Build proof-stage, which generates, searches and replays the goals of a
# checked package for the `kamotsu` program.
#   build.sh COMPILER NEW_PROGRAM [NEW_TESTS]
set -eu
if [ "$#" -ne 2 ] && [ "$#" -ne 3 ]; then echo "usage: build.sh COMPILER NEW_PROGRAM [NEW_TESTS]" >&2; exit 2; fi
absolute() { case $1 in /*) echo "$1" ;; *) echo "$PWD/$1" ;; esac; }
compiler=$(absolute "$1")
out=$(absolute "$2")
tests=
if [ "$#" = 3 ]; then tests=$(absolute "$3"); fi
root=$(CDPATH='' cd "$(dirname "$0")/../.." && pwd -P)
cd "$root"
std="binary64 byte_index byte_writer bytes decimal directory file_args file_buffer file_snapshot float_shortest
    fs git_tree hex json json_object json_string json_text json_value little_endian path sha256 unicode utf8"
modules=
add() { # DIRECTORY PREFIX NAME ...
    prefix=toolchain/$1/$2
    shift 2
    for name do modules="$modules $prefix$name"; done
}
add base '' diag
add core '' wire declarations execution specs
add image '' image core_ids core_types
add validate val_ print
add interp int_ big body builtin cases code contract eval exec heap model normal run sched state types world
add obligations ob_ term class names world render spec linked defs state wd same host init place call exec \
    profile ledger items goals report closed datatypes bodies copy alpha schemas unfold big equations \
    induction ground interval footprint context range scripts contract
add nativeproof np_ abstract affine arithmetic_classes audited base big_integers calculation cases cert check \
    classes closed codec collections compute conditionals congruence constructor context countdown cuts defs \
    discrete discrete_ranges division encoding equalities exact expand finite frame_parts frames function_bounds \
    goal grid guarded_data guarded_push guards host instances instantiate integers invert joined kernel lifted \
    linear_slice lists logic lower map maps masks num observations observed open options order packed parts path \
    pointwise polynomial predicates prefix prefix_copy prefix_fold prefixes premises prep prepare products radix \
    ranges read_chain reads receipts record_cases record_paths records recursive refute refuted rejected \
    relational returns rows scalar_rows sequences sequent specialize split steps store stored sums term \
    translate transport tree truncation windows word_fields words
add nativesearch ns_ eliminate simplex witness tree search
add certify cert_ text names value toml digest semver codes schema report manifest files lock \
    evidence
add sources src_ toml object
add recipe rc_ target archive base
add lean ln_ process measure toolchain verdict evidence base driver
add certify cert_ number json
add release rel_ package profile
add commands cmd_ lessons report
add prove pv_ cache keys lean open native goals pretty lock scripts kernel second
tmp=$(mktemp -d "${TMPDIR:-/tmp}/proof-stage.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
# It carries the sources of the Lean verifier and compares the installed ones
# with them.
sh toolchain/recipe/archive.sh "$tmp/archive" toolchain/prove/main.mkt
# The module paths have no spaces.
# shellcheck disable=SC2086
sh toolchain/build-tool.sh "$compiler" toolchain/prove/main.mkt "$out" ${tests:+--tests "$tests"} --embed "$tmp/archive" --std "$std" -- $modules
