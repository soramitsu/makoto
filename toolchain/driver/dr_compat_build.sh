#!/bin/sh
# Build compat-stage, which makes, searches and replays the goals that compare
# two versions of a package for the `kamotsu` program.
#   dr_compat_build.sh COMPILER NEW_PROGRAM
set -eu
if [ "$#" -ne 2 ]; then echo "usage: dr_compat_build.sh COMPILER NEW_PROGRAM" >&2; exit 2; fi
absolute() { case $1 in /*) echo "$1" ;; *) echo "$PWD/$1" ;; esac; }
compiler=$(absolute "$1")
out=$(absolute "$2")
root=$(CDPATH='' cd "$(dirname "$0")/../.." && pwd -P)
cd "$root"
std="binary64 byte_index byte_writer bytes decimal directory file_args file_buffer file_snapshot
    float_shortest fs hex json json_object json_string json_text json_value little_endian path sha256
    unicode utf8"
modules=
add() { # DIRECTORY PREFIX NAME ...
    prefix=toolchain/$1/$2
    shift 2
    for name do modules="$modules $prefix$name"; done
}
add base '' diag
add core '' declarations execution specs wire
add image '' image core_ids core_types
add validate val_ body diag flow graph items print profile records spec types
add interp int_ big body builtin candidate cases code contract eval exec heap model normal run sched \
    state types world
add obligations ob_ alpha big bodies call class closed compat context contract copy datatypes defs \
    equations exec footprint goals ground host induction init interval items ledger linked names place profile \
    range render report same schemas scripts spec state term unfold wd world
add nativeproof np_ abstract affine arithmetic_classes audited base big_integers calculation cases cert check \
    classes closed codec collections compute conditionals congruence constructor context countdown cuts defs \
    discrete discrete_ranges division encoding equalities exact expand finite frame_parts frames function_bounds \
    goal grid guarded_data guarded_push guards host instances instantiate integers invert joined kernel lifted \
    linear_slice lists logic lower map maps masks num observations observed open options order packed parts path \
    pointwise polynomial predicates prefix prefix_copy prefix_fold prefixes premises prep prepare products radix \
    ranges read_chain reads receipts record_cases record_paths records recursive refute refuted rejected \
    relational returns rows scalar_rows sequences sequent specialize split steps store stored sums term \
    translate transport tree truncation windows word_fields words
add nativesearch ns_ eliminate search simplex tree witness
add certify cert_ codes digest evidence files json manifest names number report schema semver text \
    toml value
add sources src_ object toml
add recipe rc_ archive base target
add lean ln_ base driver evidence measure process toolchain verdict
add commands cmd_ lessons report
add prove pv_ cache goals keys lean native open
add driver dr_ compat_phase compat_refute compat_search
# The module paths have no spaces.
# shellcheck disable=SC2086
sh toolchain/build-tool.sh "$compiler" toolchain/driver/dr_compat_stage.mkt "$out" --host --std "$std" -- $modules
