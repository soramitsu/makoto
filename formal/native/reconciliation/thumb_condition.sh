#!/bin/sh
# T16 B T1 condition selection, from the pinned sources to reset
# observations. The native readers own the parsed trees, controls and
# reports. This file selects inputs and launches Clang, the machine and Lean.
set -efu
# Bash keeps set -e in command substitutions only in POSIX mode.
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
# shellcheck source=formal/native/reconciliation/proof_host.sh
. "$here/proof_host.sh"
# shellcheck source=formal/native/reconciliation/step_host.sh
. "$here/step_host.sh"

usage() {
    cat <<'END'
usage: thumb_condition.sh --arm DIR --model FILE --runtime DIR --gmp PREFIX --lean-bin DIR
                          --output NEW_DIRECTORY [--object FILE] [--clang PATH]

  --object  trusted object already built from this C source
END
}
invalid() { usage >&2; exit 2; }
arm='' model='' runtime='' gmp='' bin='' output='' object='' clang=/usr/bin/clang
while [ "$#" -gt 0 ]; do
    case "$1" in
        --help|-h) usage; exit 0 ;;
        --*=*) option=${1%%=*} value=${1#*=}; shift ;;
        --*) [ "$#" -ge 2 ] || invalid; option=$1 value=$2; shift 2 ;;
        *) invalid ;;
    esac
    case "$option" in
        --arm) arm=$value ;;
        --model) model=$value ;;
        --runtime) runtime=$value ;;
        --gmp) gmp=$value ;;
        --lean-bin) bin=$value ;;
        --output) output=$value ;;
        --object) object=$value ;;
        --clang) clang=$value ;;
        *) invalid ;;
    esac
done
for value in "$arm" "$model" "$runtime" "$gmp" "$bin" "$output" "$clang"; do
    [ -n "$value" ] || invalid
done
step_start
data=$work/data
arm=$(step_folder "$arm")
runtime=$(step_folder "$runtime")
gmp=$(step_folder "$gmp")
lean=$(step_folder "$bin")
model=$(step_folder "$(dirname "$model")")/$(basename "$model")
clang=$(step_folder "$(dirname "$clang")")/$(basename "$clang")
if [ -n "$object" ]; then object=$(step_folder "$(dirname "$object")")/$(basename "$object"); fi
plan=$here/step_control/condition.json
step_inputs
step_trials
step_timer
step_new "$output"
for file in thumb_condition.c thumb_condition.sh ThumbCondition.lean TopControl.lean top_depth.json \
            step_host.sh proof_host.sh; do
    cp "$here/$file" "$out/$file"
done
step_copy step_control thumb_trials dispatch_clauses dispatch_decode thumb_predicates top_probes
mkdir "$out/path_controls"
cp "$here/path_controls/enter.c" "$out/path_controls/enter.c"

# In the trial of an edit, `fault` separates a failure of this script from
# the refusal of a reader.
fault=1
# setup INPUTS PREFIX renders both setup wrappers as ConditionSetup.
setup() {
    mkdir "$2.setup" || exit "$fault"
    step_control setup "$1" "$2.setup" || exit 1
    proof_call "$2.lean" thumb_predicates setup "$2.setup/programs.json"
}
# dispatch INPUTS PREFIX compares both decoders of the encoded condition.
dispatch() {
    proof_call "$2.clauses" dispatch_clauses group T16 src/instrs32.sail "$1/instrs32.sail"
    proof_call "$2.unit" dispatch_decode unit T16 "$1/__DecodeT16"
    proof_json "$2.unit" /0 >"$2.rows" || exit "$fault"
    proof_archive array "$2.clauses" "$2.rows" >"$2.pair" || exit "$fault"
    proof_call "$2.dispatch" thumb_predicates dispatch "$2.pair"
}
definitions() { step_control definitions "$1" >"$2.sail" || exit 1; }
values() {
    definitions "$1" "$2"
    step_control procedures "$1" >"$2.c" || exit 1
    proof_call "$2.values" thumb_predicates values "$2.sail" "$2.c"
}

mkdir "$data/gate"
step_control gate "$plan" "$arm/src" "$model" "$data/gate"
setup "$data/gate" "$data/base"
for side in fromSail fromC; do
    proof_call "$data/$side" thumb_predicates links "$data/base.setup/$side.json"
done
proof_archive object fromSail "$data/fromSail" fromC "$data/fromC" >"$data/links"
dispatch "$data/gate" "$data/base"
values "$data/gate" "$data/base"

# Each edit must be refused or change the statement tree.
proof_json "$plan" /controls >"$data/edits"
total=$(proof_archive count "$data/edits")
i=0
set --
while [ "$i" -lt "$total" ]; do
    changed=$data/edit$i
    mkdir "$changed"
    name=$(proof_value "$data/edits" "/$i/1")
    title=$(step_control edit "$plan" "$i" "$data/gate" "$changed")
    set +f
    for file in "$data/gate"/*; do [ -e "$changed/${file##*/}" ] || cp "$file" "$changed/"; done
    set -f
    case $name in
        instrs32.sail) trial=sail ;;
        __DecodeT16) trial=dispatch ;;
        __DefaultCond|__SetThisInstrDetails) trial=setup ;;
        *) trial=values ;;
    esac
    status=0
    (
        fault=2
        if [ "$trial" = sail ]; then
            definitions "$changed" "$changed.out"
            proof_call "$changed.out.matrix" thumb_predicates sail "$changed.out.sail"
        else
            "$trial" "$changed" "$changed.out"
        fi
    ) 2>"$changed.reason" || status=$?
    if [ "$status" = 0 ]; then
        [ "$trial" = setup ] || proof_die "undetected edit $title"
        step_differ "$changed.out.lean" "$data/base.lean" || proof_die "undetected edit $title"
        printf 'changed statement tree' >"$changed.reason"
    else
        [ "$status" = 1 ] || proof_die "failed trial $title: $(cat "$changed.reason")"
        step_judged "$changed.reason"
        reason=$(cat "$changed.reason")
        printf '%s' "$reason" >"$changed.reason"
    fi
    proof_archive strings "$changed.reason" >"$changed.list"
    proof_json "$changed.list" /0 >"$changed.verdict"
    set -- "$@" "$title" "$changed.verdict"
    i=$((i + 1))
done
proof_archive object "$@" >"$data/mutations"
cp "$data/base.lean" "$out/ConditionSetup.lean"
proof_json "$plan" /sources >"$data/sources"
proof_archive object sources "$data/sources" C "$data/gate/functions.json" fetch_links "$data/links" \
    dispatch "$data/base.dispatch" tables "$data/base.values" >"$data/bindings"
step_control pretty "$data/bindings" >"$out/bindings.json"

# Reset a fresh process for every flag combination and condition.
probe=$data/probe
mkdir "$probe"
step_runtime "$runtime" "$probe"
cp "$data/gate/thumb_abi.h" "$out/thumb_abi.h"
cp "$data/gate/thumb_abi.h" "$here/thumb_condition.c" "$probe/"
if [ -n "$object" ]; then
    cp "$object" "$probe/model.o"
    cached=true
else
    step_pin "$model" "$(proof_value "$plan" /model)" "$probe/armv9.c"
    (CDPATH='' cd -- "$probe" && step_flags -w -Dmain=armv9main -c armv9.c -o model.o)
    cached=false
fi
# shellcheck disable=SC2086
(CDPATH='' cd -- "$probe" && step_flags thumb_condition.c $step_support model.o \
    -L "$gmp/lib" -lgmp -lz -o observe)
cond=0
while [ "$cond" -lt 14 ]; do
    flags=0
    while [ "$flags" -lt 16 ]; do
        if ! (CDPATH='' cd -- "$probe" && step_limited "$probe/observe" "$flags" "$((0xd001 + 256 * cond))") \
            </dev/null >>"$out/observations.txt" 2>"$work/tmp/diagnostic" ||
            [ -s "$work/tmp/diagnostic" ]; then
            proof_die 'reset failed'
        fi
        flags=$((flags + 1))
    done
    cond=$((cond + 1))
done
proof_json "$plan" /observations >"$data/observed"
step_pin "$out/observations.txt" "$(proof_value "$plan" /observations)"
step_control certificate "$data/base.values" "$out/observations.txt" >"$out/ConditionObserved.lean"

# Check every export, then refuse three false statements.
step_transcript output
step_run pass lean --version
version=$(cat "$log")
modules='TopControl ConditionSetup ThumbCondition ConditionObserved'
# shellcheck disable=SC2086
step_modules $modules
proof_json "$plan" /theorems >"$data/names"
step_control queries ConditionObserved NiuePay.TopControl.ThumbGate. "$data/names" >"$out/ConditionAxioms.lean"
step_lean pass ConditionAxioms.lean
step_control ledger "$out/ConditionAxioms.lean" "$log" 'unexpected axiom report' 'extra axiom' \
    'proof ledger' >"$data/axioms"
i=0
set --
for claim in 'holds 0 14 = holds 0 (field 0xd001)' 'holds 4 14 = holds 4 (field 0xd101)' 'differing = 0'; do
    printf 'import ConditionObserved\nopen NiuePay.TopControl.ThumbGate\nexample : %s := by rfl\n' \
        "$claim" >"$out/BadGate$i.lean"
    step_lean false "BadGate$i.lean"
    printf '%s' "$claim" >"$data/claim$i"
    set -- "$@" "$data/claim$i"
    i=$((i + 1))
done
step_objects
proof_archive strings "$@" >"$data/rejected"
step_quote "$version" >"$data/version"
# shellcheck disable=SC2086
step_list $modules >"$data/modules"
proof_archive object version "$data/version" modules "$data/modules" axioms "$data/axioms" \
    rejected "$data/rejected" >"$data/proof"
proof_json "$plan" /model >"$data/pin"
step_sum "$data/binary" "$probe/model.o"
step_compiler "$data/compiler"
printf '%s' "$cached" >"$data/cached"
proof_archive object model "$data/pin" object "$data/binary" trusted_cached_object "$data/cached" \
    runtime "$work/runtime.json" compiler "$data/compiler" >"$data/native"
cat >"$data/fixed" <<'END'
{"reset_trials": 224, "instructions_per_reset": 13, "flag_combinations": 16, "conditions": 14,
 "words": 3584, "C_gate_paths": 7168, "disagreements": 112,
 "scope": "T16 B T1, condition 0 through 13, IT zero. Predicate and gate checks exercise both truth outcomes. Reset observations use imm8=1 and PC=4096."}
END
proof_archive object native "$data/native" observations "$data/observed" proof "$data/proof" \
    mutations "$data/mutations" >"$data/first"
proof_archive overlay "$data/first" "$data/fixed" >"$data/report"
step_control report "$out" "$data/report"
printf 'All 224 branch trials taken. 112 encoded predicates false, %s theorems rechecked.\n' \
    "$(proof_archive count "$data/axioms")"
finished=yes
