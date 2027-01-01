#!/bin/sh
# Verify all instructions on the retail success path in 33 Sail executions.
#
# Each segment starts from a proposed visible state. Makoto programs compare
# every boundary byte and all registers, reconstruct every PC and compare
# the byte counts and footprints of the Sail runtime with Unicorn. A fresh
# replay builds the model and never executes an archived file. Reading an
# archive alone checks its consistency, not that the model ran.
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
usage() {
    echo 'usage: vector_segmented.sh --evidence DIR --output NEW-DIR --lean-bin DIR --unicorn-sdk DIR'
    echo '         (--snapshot FILE --runtime DIR --gmp DIR [--jobs 1..16] | --archive DIR)'
    echo '       vector_segmented.sh --continuous --evidence DIR --output NEW-DIR --lean-bin DIR --unicorn-sdk DIR'
    echo '         --snapshot FILE --sail-source FILE (--runtime DIR --gmp DIR | --archive DIR)'
    echo '       vector_segmented.sh --controls --unicorn-sdk DIR [--archive DIR [--evidence DIR]]'
    echo '       vector_segmented.sh --continuous --controls [--unicorn-sdk DIR]'
    echo '       vector_segmented.sh --seed-observe NEW-FILES EVIDENCE OUTPUT [SNAPSHOT SAIL ARCHIVE]'
}
invalid() { usage >&2; exit 2; }
refuse() { echo "$1" >&2; exit 1; }
evidence='' output='' snapshot='' runtime='' gmp='' archive='' lean='' decoder='' jobs=''
sdk=${UNICORN_SDK:-} continuous=0 mode=qualify folder=''
absolute() { case $1 in /*) echo "$1" ;; *) echo "$PWD/$1" ;; esac; }
if [ "${1:-}" = --seed-observe ]; then
    [ "$#" = 4 ] || [ "$#" = 7 ] || invalid
    mode=seed
    folder=$(absolute "$2") evidence=$(absolute "$3") output=$(absolute "$4")
    if [ "$#" = 7 ]; then
        snapshot=$(absolute "$5") decoder=$(absolute "$6") archive=$(absolute "$7")
    fi
    shift "$#"
fi
while [ "$#" -gt 0 ]; do
    case $1 in
        --help|-h) usage; exit 0 ;;
        --continuous) continuous=1; shift; continue ;;
        --controls) mode=controls; shift; continue ;;
        --*=*) flag=${1%%=*} value=${1#*=}; shift ;;
        --*) [ "$#" -ge 2 ] || invalid
            case $2 in -*) invalid ;; esac
            flag=$1 value=$2; shift 2 ;;
        *) invalid ;;
    esac
    [ -n "$value" ] || invalid
    if [ "$flag" = --jobs ]; then
        case $value in *[!0-9]*) invalid ;; esac
        jobs=$value
        continue
    fi
    value=$(absolute "$value")
    case $flag in
        --evidence) evidence=$value ;;
        --output) output=$value ;;
        --snapshot) snapshot=$value ;;
        --runtime) runtime=$value ;;
        --gmp) gmp=$value ;;
        --archive) archive=$value ;;
        --lean-bin) lean=$value ;;
        --sail-source) decoder=$value ;;
        --unicorn-sdk) sdk=$value ;;
        *) invalid ;;
    esac
done
case $mode-$continuous in
    controls-1) [ -z "$evidence$output$snapshot$runtime$gmp$archive$lean$decoder$jobs" ] || invalid
        archive=${MAKOTO_SAIL_RUN:-} ;;
    controls-0) [ -z "$output$snapshot$runtime$gmp$lean$decoder$jobs" ] && [ -n "$sdk" ] || invalid
        archive=${archive:-${MAKOTO_SAIL_SEGMENTS:-}} ;;
    qualify-1) [ -n "$evidence" ] && [ -n "$output" ] && [ -n "$lean" ] && [ -n "$snapshot" ] &&
        [ -n "$decoder" ] && [ -z "$jobs" ] || invalid ;;
    qualify-0) [ -n "$evidence" ] && [ -n "$output" ] && [ -n "$lean" ] && [ -z "$decoder" ] || invalid
        jobs=${jobs:-1}
        [ "$jobs" -ge 1 ] && [ "$jobs" -le 16 ] || refuse 'use between one and sixteen model workers' ;;
esac
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
if [ "$mode" = controls ]; then evidence=${evidence:-$here/../../../target/services-02}; fi
if [ "$mode-$continuous-${archive:+archive}" != controls-1- ]; then [ -n "$sdk" ] || invalid; fi

work=$(mktemp -d)
work=$(CDPATH='' cd -- "$work" && pwd)
finished=
# Status 3 separates a refusal from an error of the run inside this script.
trap 'status=$?; rm -rf "$work"; [ "$status" != 3 ] || status=1; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
trap 'exit 1' HUP INT TERM
# shellcheck source=segment_host.sh
. "$here/segment_host.sh"
segment_tools
files=$SEGMENT_FILES
if [ "$mode" != controls ] || [ "$continuous" = 0 ]; then
    SEGMENT_FRAMES=${SEGMENT_FRAMES:-$(segment_compiled segment_frames)}
    STEP_CONTROLS=${STEP_CONTROLS:-$(segment_compiled step_controls)}
fi

# checkpoints PLAN STATES OUT ; write the Lean module of the 34 states.
checkpoints() {
    ask_checker "$SEGMENT_TRIAL" states "$2" >"$work/encoded" || return 1
    segment_ask "$SEGMENT_FRAMES" render "$1" "$work/encoded" >"$3" || return
    sum=$(segment_digest "$3")
    [ "${#sum}" = 64 ] || return 1
    [ "$sum" = 9fc2ce78931ad7923ccb0547744fbd9a32c2e8fb7193d19116cae1b7be875b18 ] ||
        segment_refuse 'different retail projection'
}
# ledgers SOURCE PLAN ; compare the prefix sums of the Lean source.
ledgers() {
    ask_checker "$files" member prefixes "$2" >"$work/prefixes" || return 1
    segment_ask "$SEGMENT_FRAMES" records "$1" "$work/prefixes" >"$work/answer" || return
    [ "$(cat "$work/answer")" = ok ] || segment_refuse 'different retail prefix sums'
}
execution() {
    if [ "$continuous" = 1 ]; then printf '[%s,%s,%s,%s,%s]' "$@" >"$work/flags" || return 1
        segment_ask "$SAIL_PACKETS" execution "$work/flags"
    else printf '[%s,%s,%s,%s]' "$@" >"$work/flags" || return 1
        segment_ask "$SEGMENT_REPLAY" execution "$work/flags"
    fi
}
given() { if [ -n "$1" ]; then echo true; else echo false; fi; }
if [ "$mode" = controls ]; then
    # shellcheck source=segment_trial/controls.sh
    . "$here/segment_trial/controls.sh"
    finished=yes
    exit 0
fi

# publish FILE CHECKER ARGS... ; write a result only after a full answer.
publish() {
    goal=$1
    shift
    ask_checker "$@" >"$work/answered" || return
    cp "$work/answered" "$goal"
}
# origin OUT ; the measured release, its C and the generated kernel.
origin() { sh "$here/vector_verify.sh" --evidence "$evidence" --source-only >"$1"; }
# registers ; bind the support of every hidden register to the archive.
registers() {
    sh "$here/vector_hidden.sh" --snapshot "$snapshot" --sail "$decoder" \
        --image "$evidence/niuepay-vector/chain/measure" --segments "$1" --output "$work/registers" >/dev/null
    publish "$output/support.json" "$files" support "$work/registers/registers.json"
    ask_checker "$SAIL_PACKETS" register-record "$output/support.json" >"$work/register-record"
}
# modules ; collect every Lean source and its expected reports in order.
modules() {
    trial=$work/trial
    sh "$here/vector_verify.sh" --evidence "$evidence" --sources-only >"$work/grouped"
    checkpoints "$trial/plan" "$trial/trial/states" "$work/projection"
    ask_checker "$SEGMENT_REPLAY" sources "$here" "$here/segment_replay/modules.json" "$work/projection" >"$work/extra"
    ask_checker "$files" merge "$work/grouped" "$work/extra" >"$work/sources"
    ask_checker "$files" merge "$here/grouped_project/prints.json" "$here/segment_replay/modules.json" >"$work/reports"
    ask_checker "$files" text RetailPrefixes "$work/sources" >"$work/ledger-source"
    ledgers "$work/ledger-source" "$trial/plan"
    if [ "$continuous" = 1 ]; then
        ask_checker "$files" sorted "$output/support.json" >"$work/support"
        ask_checker "$files" sorted "$trial/plan" >"$work/bound"
        ask_checker "$SAIL_PACKETS" binding "$work/bound" "$work/support" >"$work/answer"
        for name in registers graph; do
            ask_checker "$HIDDEN_SOURCES" "$name" "$work/support" >"$work/$name.columns"
            ask_checker "$HIDDEN_GRAPH" "$name" "$work/$name.columns" >"$work/$name.lean"
        done
        ask_checker "$HIDDEN_SOURCES" archived "$work/support" "$work/registers.lean" "$work/graph.lean" >"$work/answer"
        ask_checker "$SAIL_PACKETS" sources "$here" "$here/sail_packets/continuous.json" "$work/bound" "$work/support" \
            "$work/registers.lean" "$work/graph.lean" >"$work/extra"
        ask_checker "$files" merge "$work/sources" "$work/extra" >"$work/all"
        mv "$work/all" "$work/sources"
        ask_checker "$files" merge "$work/reports" "$here/sail_packets/continuous.json" >"$work/all"
        mv "$work/all" "$work/reports"
    fi
    ask_checker "$files" inventory "$work/reports" "$work/sources" >"$work/answer"
    ask_checker "$files" sorted "$work/reports" >"$work/prints"
}
if [ "$mode" = seed ] && [ -n "$archive" ]; then continuous=1; fi
if [ "$continuous" = 1 ]; then
    HIDDEN_SOURCES=${HIDDEN_SOURCES:-$(segment_compiled hidden_sources)}
    HIDDEN_GRAPH=${HIDDEN_GRAPH:-$(segment_compiled hidden_graph)}
    export HIDDEN_SOURCES HIDDEN_GRAPH
fi

if [ "$mode" = seed ]; then
    # Fresh grouped, Unicorn and optional model observations for the reader
    # of retail_seed_audit.sh. No file of an earlier run may stand in.
    for name in "$folder/source" "$folder/plan" "$folder/images" ${archive:+"$output/support.json" "$output/checked.json"}; do
        [ ! -e "$name" ] || refuse "$name exists"
    done
    segment_propose "$evidence" "$work/trial"
    trial=$work/trial/trial
    if [ -n "$archive" ]; then
        segment_continuous "$work/trial" "$archive" 0 "$work/checked"
        registers "$archive"
        { printf '{"registers":'; cat "$work/register-record"; printf '}'; } >"$work/record.registers"
        ask_checker "$files" merge "$work/checked" "$work/record.registers" >"$work/result"
        publish "$output/checked.json" "$files" pretty "$work/result"
        cp "$trial/image" "$folder/image"
        cp "$work/boot" "$folder/request"
    fi
    origin "$work/origin"
    publish "$folder/source" "$files" pretty "$work/origin"
    publish "$folder/plan" "$files" pretty "$work/trial/plan"
    publish "$folder/images" "$files" pretty "$work/trial/images"
    at=0
    column=0
    for length in 1000000 8000000 8000000 8000000 8000000 8000000 8000000 1000000; do
        publish "$folder/c$column" "$SEGMENT_TRIAL" slice "$trial/columns" "$at" "$length"
        at=$((at+length))
        column=$((column+1))
    done
    modules
    publish "$folder/base" "$files" ordered "$work/sources"
    finished=yes
    exit 0
fi

if [ "$continuous" = 1 ]; then
    execution "$(given "$snapshot")" "$(given "$runtime")" "$(given "$gmp")" "$(given "$archive")" true >"$work/mode"
else
    execution "$(given "$snapshot")" "$(given "$runtime")" "$(given "$gmp")" "$(given "$archive")" >"$work/mode"
fi
mkdir "$output"
origin "$work/origin"
segment_propose "$evidence" "$work/trial"
publish "$output/schedule.json" "$files" pretty "$work/trial/plan"

model() {
    SAIL_SNAPSHOT=${SAIL_SNAPSHOT:-$(segment_self_hosted sail_snapshot)}
    export SAIL_SNAPSHOT STEP_CONTROLS
    sh "$here/sail_model.sh" "$snapshot" "$runtime" "$gmp" "$work/model" "$1"
}
# simulate INDEX ; one process receives one request and an end marker. It
# owns the trace files until it exits. Image bytes are never host code.
simulate() (
    segment_request "$1" "$work/trial" "$work/request$1" || exit 1
    mkdir "$output/segments/$1" || exit 1
    cd "$output/segments/$1" || exit 1
    "$work/model/sail-steps" <"$work/request$1" >out || exit 1
    rm "$work/request$1" "$work/request$1".*
)
# execute INDEX... ; run up to JOBS segments at a time.
execute() {
    while [ "$#" -gt 0 ]; do
        running='' count=0
        while [ "$#" -gt 0 ] && [ "$count" -lt "$jobs" ]; do
            simulate "$1" &
            running="$running $!" count=$((count+1))
            shift
        done
        status=0
        for pid in $running; do wait "$pid" || status=1; done
        [ "$status" = 0 ] || refuse 'a Sail segment failed'
    done
}
# prove ; check the generated sources with Lean, in import order.
prove() {
    modules
    MAKOTO_PROJECTION=${MAKOTO_PROJECTION:-$(segment_compiled projection)}
    schedule=${LEAN_SCHEDULE:-$(segment_compiled lean_schedule)}
    mkdir "$output/lean"
    sh "$here/projection/compile.sh" "$work" "$output/lean" "$(CDPATH='' cd -- "$lean" && pwd)" \
        "$MAKOTO_PROJECTION" "$schedule" >"$work/modules"
    if [ "$continuous" = 1 ]; then ask_checker "$files" proved "$work/reports" "$work/modules" >"$work/answer"; fi
    ask_checker "$files" proof "$work/version" "$work/modules" >"$work/lean"
}

if [ "$continuous" = 1 ]; then
    if [ -z "$archive" ]; then
        archive=$output/run
        model continuous
        segment_boot "$work/trial" "$work/boot"
        mkdir "$archive"
        i=0
        while [ "$i" -lt 33 ]; do mkdir "$archive/$i"; i=$((i+1)); done
        (cd "$archive" && "$work/model/sail-steps" <"$work/boot" >control.bin 2>steps.log)
    fi
    segment_continuous "$work/trial" "$archive" 0 "$work/checked"
    registers "$archive"
    prove
    { printf '{"registers":'; cat "$work/register-record"; printf '}'; } >"$work/record.registers"
    ask_checker "$files" merge "$work/checked" "$work/record.registers" >"$work/result"
else
    prove
    if [ -z "$archive" ]; then
        archive=$output/segments
        model trace
        mkdir "$archive"
        # Run longer segments first. All state joins are checked in program order.
        execute 1 3 5 7 9 11 13 15 17 19 21 23 25 27 29 31 0 2 4 6 8 10 12 14 16 18 20 22 24 26 28 30 32
    fi
    segment_verify "$work/trial" "$archive" "$work/result"
fi
ask_checker "$files" origin "$(cat "$work/mode")" "$work/origin" >"$work/meta"
ask_checker "$SEGMENT_REPLAY" report "$work/meta" "$output/schedule.json" "$work/result" "$work/lean" >"$work/report"
i=0
for name in lean.json checked.json summary.json; do
    publish "$output/$name" "$files" part "$i" "$work/report"
    i=$((i+1))
done
ask_checker "$files" part 3 "$work/report"
finished=yes
