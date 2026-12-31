#!/bin/sh
# Run complete, unscripted Arm machines from reset using only RAM as input,
# or audit a recorded collection against the width proof. The native
# readers own every parsed value and report. This file launches Clang,
# the machines and Lean.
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
usage: thumb_reset.sh --model FILE --runtime DIR --gmp PREFIX --clang PATH --output NEW_DIRECTORY
                      [--jobs 1|2 | --object FILE]
       thumb_reset.sh --model FILE --collection DIR --arm DIR --lean-bin DIR --output NEW_DIRECTORY

  --collection  audit a previously recorded reset collection
  --object      execute an explicitly trusted local object as a variant
END
}
invalid() {
    usage >&2
    [ "$#" = 0 ] || echo "thumb_reset.sh: error: $1" >&2
    exit 2
}
model='' runtime='' gmp='' clang='' collection='' arm='' bin='' output='' jobs=1 object=''
while [ "$#" -gt 0 ]; do
    case "$1" in
        --help|-h) usage; exit 0 ;;
        --*=*) option=${1%%=*} value=${1#*=}; shift ;;
        --*) [ "$#" -ge 2 ] || invalid; option=$1 value=$2; shift 2 ;;
        *) invalid ;;
    esac
    case "$option" in
        --model) model=$value ;;
        --runtime) runtime=$value ;;
        --gmp) gmp=$value ;;
        --clang) clang=$value ;;
        --collection) collection=$value ;;
        --arm) arm=$value ;;
        --lean-bin) bin=$value ;;
        --output) output=$value ;;
        --object) object=$value ;;
        --jobs) case "$value" in 1|2) jobs=$value ;; *) invalid ;; esac ;;
        *) invalid ;;
    esac
done
if [ -z "$model" ] || [ -z "$output" ]; then invalid; fi
if [ -n "$collection" ]; then
    if [ -z "$arm" ] || [ -z "$bin" ] || [ -n "$object$runtime$gmp$clang" ]; then
        invalid 'use --arm and --lean-bin with --collection, omitting recording options'
    fi
elif [ -n "$arm$bin" ] || [ -z "$runtime" ] || [ -z "$gmp" ] || [ -z "$clang" ]; then
    invalid 'recording requires --runtime, --gmp and --clang. Use --collection for an audit'
fi

step_start
data=$work/data
plan=$here/thumb_trials/plan.json
reset=$here/step_control/reset.json
model=$(step_folder "$(dirname "$model")")/$(basename "$model")
step_inputs
step_trials
if [ -n "$runtime" ]; then
    runtime=$(step_folder "$runtime")
    gmp=$(step_folder "$gmp")
    clang=$(step_folder "$(dirname "$clang")")/$(basename "$clang")
    step_timer
fi

# observe MACHINE OUTPUT runs every case of the plan in a fresh process.
observe() {
    machine=$1
    decoded=$2
    streams=$decoded.streams
    mkdir "$streams"
    proof_call "$streams.cases" step_control cases "$plan"
    n=100
    while read -r args; do
        status=0
        # The arguments are decimal numbers.
        # shellcheck disable=SC2086
        step_limited "$machine" $args </dev/null >"$streams/$n" 2>"$streams.log" || status=$?
        [ "$status" = 0 ] || proof_die "reset machine status $status for $args"
        if [ -s "$streams.log" ]; then
            printf 'unexpected diagnostic ' >&2
            head -c 200 "$streams.log" >&2
            exit 1
        fi
        n=$((n + 1))
    done <"$streams.cases"
    set +f
    proof_call "$streams.json" proof_archive strings "$streams"/*
    set -f
    step_read "$streams.rows" thumb_trials observations "$plan" "$streams.json"
    proof_call "$decoded" step_control pretty "$streams.rows"
}

# Derive both repaired models from the pinned one. Set `original`,
# `wrapper` and `extended`, with the patches and sites in $data.
versions() {
    original=$data/original.c
    wrapper=$data/wrapper.c
    extended=$data/extended.c
    step_pin "$model" "$(proof_value "$reset" /models/original)" "$original"
    step_emission "$original" "$data/wrapper.patch" "$wrapper"
    step_match "$wrapper" "$(proof_value "$reset" /models/wrapper)" 'expected the two-edit wrapper derivative'
    step_read "$data/packet" thumb_trials width "$wrapper"
    head -n 1 "$data/packet" >"$data/sites"
    tail -n +2 "$data/packet" >"$data/tail"
    step_control split "$data/tail" "$data/width.patch" "$extended"
    step_match "$extended" "$(proof_value "$reset" /models/extended)" 'wrong C identities'
}

if [ -n "$object" ]; then
    # Execute an explicitly trusted local object and label its trace.
    step_new "$output"
    probe=$data/probe
    mkdir "$probe"
    step_runtime "$runtime" "$probe"
    cp "$model" "$data/model.c"
    proof_call "$probe/thumb_abi.h" step_control abi "$data/model.c"
    cp "$here/thumb_machine.c" "$probe/"
    cp "$object" "$probe/model.o"
    # shellcheck disable=SC2086
    (CDPATH='' cd -- "$probe" && step_flags thumb_machine.c $step_support model.o \
        -L "$gmp/lib" -lgmp -lz -o machine)
    step_built "$probe/machine"
    observe "$probe/machine" "$data/observations.json"
    cp "$data/observations.json" "$out/observations.json"
    step_sum "$data/hash1" "$data/model.c"
    step_sum "$data/hash2" "$probe/model.o"
    step_sum "$data/hash3" "$out/observations.json"
    proof_call "$data/hashes" proof_archive array "$data/hash1" "$data/hash2" "$data/hash3"
    step_read "$data/profile" thumb_trials profile "$plan" "$data/hashes"
    proof_call "$data/report" step_control pretty "$data/profile"
    proof_call "$data/line" step_control spaced "$data/profile"
    cp "$data/report" "$out/report.json"
    tr '"' "'" <"$data/line"
    finished=yes
    exit 0
fi

if [ -z "$collection" ]; then
    # Build the three models and run every case from reset.
    step_new "$output"
    versions
    cp "$data/wrapper.patch" "$data/width.patch" "$out/"
    proof_call "$out/sites.json" step_control pretty "$data/sites"
    proof_call "$out/thumb_abi.h" step_control abi "$original"
    cp "$here/thumb_machine.c" "$out/"
    probe=$data/probe
    mkdir "$probe"
    step_runtime "$runtime" "$probe"
    cp "$out/thumb_abi.h" "$out/thumb_machine.c" "$probe/"
    # shellcheck disable=SC2086
    (CDPATH='' cd -- "$probe" && step_flags -I "$probe" -c thumb_machine.c $step_support &&
        for file in thumb_machine.c $step_support; do step_built "${file%.c}.o"; done)
    build() {
        folder=$data/build-$1
        mkdir "$folder"
        mv "$data/$1.c" "$folder/armv9.c"
        (
            CDPATH='' cd -- "$folder" || exit 1
            step_flags -I "$probe" -w -Dmain=armv9main -c armv9.c || exit 1
            step_built armv9.o
            set --
            for file in thumb_machine.c $step_support; do set -- "$@" "$probe/${file%.c}.o"; done
            "$clang" "$@" armv9.o -L "$gmp/lib" -lgmp -lz -o machine || exit 1
            step_built machine
        ) || exit 1
        observe "$folder/machine" "$folder/observations"
        step_match "$folder/observations" "$(proof_value "$plan" "/profiles/$1")" "wrong input $1.json"
        cp "$folder/observations" "$out/$1.json"
        trials=$(step_count "$out/$1.json")
        printf '%s %s complete reset trials\n' "$1" "$trials"
        step_sum "$folder/digest" "$folder/armv9.o"
    }
    # The shared functions keep their last answer and reason in $work. Two
    # builds that run side by side must not share it.
    apart() {
        mkdir "$data/apart-$1" "$data/apart-$1/tmp" || exit 1
        ln -s "$work/readers" "$work/enter" "$data/apart-$1/" || exit 1
        work=$data/apart-$1
        build "$1"
    }
    if [ "$jobs" = 2 ]; then
        (apart original) & first=$!
        (apart wrapper) & second=$!
        failed=0
        wait "$first" || failed=1
        wait "$second" || failed=1
        [ "$failed" = 0 ] || exit 1
        build extended
    else
        for name in original wrapper extended; do build "$name"; done
    fi
    proof_call "$data/objects" proof_archive object original "$data/build-original/digest" \
        wrapper "$data/build-wrapper/digest" extended "$data/build-extended/digest"
    proof_call "$data/models" proof_archive get "$reset" /models
    for key in cases fields profiles; do
        proof_call "$data/$key" proof_archive get "$plan" "/$key"
    done
    step_compiler "$data/compiler"
    proof_call "$data/collected" proof_archive object model "$data/models" objects "$data/objects" \
        runtime "$work/runtime.json" \
        observations "$data/profiles" compiler "$data/compiler" cases "$data/cases" \
        fields "$data/fields"
    step_control collection "$out" "$data/collected"
    finished=yes
    exit 0
fi

# Audit a collection. Bind its files, both patches and the controller.
arm=$(step_folder "$arm")
lean=$(step_folder "$bin")
collection=$(step_folder "$collection")
step_new "$output"
proof_call "$data/models" proof_archive get "$reset" /models
proof_call "$data/runtime" proof_archive get "$here/top_probes/abi.json" /runtime
proof_call "$data/config" proof_archive object model "$data/models" runtime "$data/runtime"
cp "$collection/collection.json" "$data/collection.json"
step_read "$data/manifest" thumb_width manifest "$plan" "$data/config" "$data/collection.json"
step_control pinned "$collection" "$data/manifest"
proof_call "$data/sources" proof_archive get "$reset" /sources
[ "$(proof_archive count "$data/sources")" = 7 ] || proof_die 'Sail source inventory'
mkdir "$data/arm"
set --
for name in fetch.sail v8_base.sail instrs32.sail elfmain.sail prelude.sail impdefs.sail reset.sail; do
    step_pin "$arm/src/$name" "$(proof_value "$reset" "/sources/$name")" "$data/arm/$name"
    set -- "$@" "$data/arm/$name"
done
step_read "$data/uses" thumb_width sail "$@"
versions
if ! cmp -s "$collection/wrapper.patch" "$data/wrapper.patch" ||
    ! cmp -s "$collection/width.patch" "$data/width.patch"; then proof_die 'wrong patch'; fi
proof_call "$data/sites.json" step_control pretty "$data/sites"
proof_call "$data/recorded-sites" step_control pretty "$collection/sites.json"
cmp -s "$data/sites.json" "$data/recorded-sites" || proof_die 'width span identity'
proof_call "$data/thumb_abi.h" step_control abi "$original"
cmp -s "$collection/thumb_abi.h" "$data/thumb_abi.h" || proof_die 'changed ABI'
cmp -s "$collection/thumb_machine.c" "$here/thumb_machine.c" || proof_die 'changed controller'

# Project the width choices of each model and state every observed row.
set --
for name in original wrapper extended; do
    step_read "$data/bodies" thumb_trials bodies "$data/$name.c"
    step_control split "$data/bodies" "$data/$name.a32" "$data/$name.rest"
    step_control split "$data/$name.rest" "$data/$name.a64" "$data/$name.pc"
    step_read "$data/$name.choices" thumb_width choices "$data/$name.c" "$data/$name.a32" \
        "$data/$name.a64" "$data/$name.pc"
    step_pin "$collection/$name.json" "$(proof_value "$plan" "/profiles/$name")" "$data/$name.json"
    set -- "$@" "$name" "$data/$name.choices"
done
proof_call "$data/choices" proof_archive object "$@"
proof_call "$data/traces" proof_archive object original "$data/original.json" wrapper "$data/wrapper.json" \
    extended "$data/extended.json"
step_read "$data/inputs" thumb_width emit "$plan" "$data/choices" "$data/traces"
proof_call "$data/differences" proof_archive get "$data/inputs" /differences
proof_call "$out/differences.json" step_control pretty "$data/differences"
proof_call "$out/ThumbCases.lean" proof_archive text "$data/inputs" /cases
cp "$here/ThumbWidth.lean" "$out/ThumbWidth.lean"
step_transcript output
step_version
step_modules ThumbWidth ThumbCases
proof_call "$out/ThumbAxioms.lean" proof_archive text "$data/inputs" /axioms
step_lean pass ThumbAxioms.lean
cp "$log" "$data/reports"
proof_call "$out/ThumbWrong.lean" proof_archive text "$data/inputs" /negative
step_lean fail ThumbWrong.lean
proof_call "$data/targets" proof_archive get "$data/inputs" /targets
step_read "$data/ledger" thumb_width review "$out/ThumbAxioms.lean" "$data/targets" "$data/reports" "$log"
# The false statements and compiled modules are not part of the packet.
mv "$out/ThumbWrong.lean" "$work/tmp/"
step_objects

step_copy step_control top_probes wrapper_repair thumb_trials thumb_width
for file in thumb_reset.sh thumb_machine.c step_host.sh proof_host.sh; do cp "$here/$file" "$out/$file"; done
step_quote "$data/version" "$version"
for key in edits distinct summary; do proof_call "$data/$key" proof_archive get "$data/inputs" "/$key"; done
proof_call "$data/proof" proof_archive object lean "$data/version" axioms "$data/ledger" \
    false_observations "$data/edits"
step_sum "$data/collected" "$data/collection.json"
proof_call "$data/profiles" proof_archive get "$plan" /profiles
proof_call "$data/more" proof_archive object collection "$data/collected" model "$data/models" \
    sources "$data/sources" \
    choices "$data/choices" source_width_uses "$data/uses" trace "$data/profiles" \
    distinct_rows "$data/distinct" proof "$data/proof"
proof_call "$data/report" proof_archive overlay "$data/summary" "$data/more"
checks=$(step_count "$data/ledger")
trials=$(step_ask get "$data/summary" /trials)
states=$(step_ask get "$data/summary" /states)
wrong=$(step_count "$data/edits")
step_control report "$out" "$data/report"
printf '%s proof checks, %s complete reset trials, %s rows, %s false observations rejected\n' \
    "$checks" "$trials" "$states" "$wrong"
finished=yes
