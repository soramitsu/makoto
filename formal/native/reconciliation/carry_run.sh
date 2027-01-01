#!/usr/bin/env bash
# Recheck the frozen tools, releases and native goal transition. The
# independent benchmark owns the source transformations and input fixtures.
set -euo pipefail
# shellcheck source=release_host.sh
source "$(dirname "$0")/release_host.sh"

usage() {
    echo 'usage: carry_run.sh --archive DIR --tools DIR --base DIR [--output NEW.json]'
    echo '       carry_run.sh --archive DIR --base DIR --controls [--pay] [--output NEW.json]'
    echo '       carry_run.sh --archive DIR --tools DIR --output NEW.json --variant'
    echo '           (payment --base DIR | room --base DIR --payment DIR | grouped | count | delta)'
    echo '       carry_run.sh --archive DIR --delta-source [--observe DIR]'
    echo '       carry_run.sh --archive DIR --count-source --observe DIR [--tools DIR | --controls]'
}
bad() { usage >&2; exit 2; }
mode=run controls='' pay='' archive='' base='' tools='' variant='' payment='' output='' observe=''
while (( $# )); do
    case $1 in
        -h|--help) usage; exit ;;
        --controls) controls=yes; shift; continue ;;
        --pay) pay=yes; shift; continue ;;
        --delta-source|--count-source)
            [[ $mode == run ]] || bad
            mode=${1#--}
            shift
            continue ;;
        --*=*) set -- "${1%%=*}" "${1#*=}" "${@:2}" ;;
    esac
    [[ $# -ge 2 && $2 && $2 != --* ]] || bad
    arg=$2
    [[ $arg == /* ]] || arg=$PWD/$arg
    case $1 in
        --archive) archive=$arg ;;
        --base) base=$arg ;;
        --payment) payment=$arg ;;
        --output) output=$arg ;;
        --tools) tools=$arg ;;
        --variant) variant=$2 ;;
        --observe) observe=$arg ;;
        *) bad ;;
    esac
    shift 2
done
[[ $archive ]] || bad
if [[ $output ]]; then [[ ! -e $output && ! -L $output ]] || bad; fi
if [[ $controls ]]; then [[ ! $tools ]] || bad; else [[ ! $pay ]] || bad; fi
if [[ $mode != run ]]; then
    [[ ! $variant && ! $base && ! $payment && ! $pay && ! $output ]] || bad
    if [[ $mode == count-source ]]; then
        [[ $observe ]] || bad
    else
        [[ ! $controls && ! $tools ]] || bad
    fi
else
    [[ ! $observe ]] || bad
    if [[ $variant ]]; then [[ $tools && $output ]] || bad; fi
    [[ $tools || $controls ]] || bad
    case $variant in
        ''|payment) [[ $base && ! $payment ]] || bad ;;
        room) [[ $base && $payment ]] || bad ;;
        grouped|count|delta) [[ ! $base && ! $payment ]] || bad ;;
        *) bad ;;
    esac
fi

verified_inputs() {
    release_inputs "$archive/$1" "$2" >"$work/$1-manifest"
    benchmark mixes "$archive/$1" "--$3" --check-inputs >"$work/$1-linked"
}

# Count uses two forms of the same comparison. With local tools, the
# caller has already checked the full grouped proof on a fresh copy.
count_source() {
    local original=$tools tree core
    tools=${tools:-$archive/tools}
    verified_inputs count-run 1633 count
    cp "$work/count-run-linked" "$observe/linked"
    benchmark count_first "$archive/run" "$observe/expected"
    if [[ $controls ]]; then return; fi
    if [[ $original ]]; then
        release_inputs "$archive/run" 844 >"$work/run-manifest"
        release_inputs "$archive/grouped-run" 1633 >"$work/grouped-run-manifest"
    else
        verified_inputs run 844 rebuilt
        verified_inputs carry 839 carry
        verified_inputs pay-run 1162 pay
        verified_inputs room-run 1635 room
        verified_inputs grouped-run 1633 grouped
        benchmark count_first "$archive/run" "$observe/package" --mutants "$archive/mutants.py"
        "$baseline" proof-pins "$here" "$work" "$work" >"$work/pins"
        read -r tree core <"$work/pins"
        "$baseline" source "$archive/run/package" "$here/baseline_checks/syntax.json" "$tree" "$core" >"$work/checked"
    fi
    benchmark mixes "$archive/count-run" --count --fixture >"$work/fixture"
    "$release" observe count "$work"
}

delta_source() {
    local rows totals transitions
    rows=${MAKOTO_DELTA_ROWS:-$(build_reader delta_rows)}
    transitions=${GOAL_TRANSITIONS:-$(build_reader goal_transitions)}
    totals=$("$rows" delta-archives "$here" "$archive")
    [[ $totals == '{"run":844,"count-run":1633,"delta-run":1796}' ]] || { echo "other totals in the delta archives: $totals" >&2; exit 1; }
    tools=$archive/tools
    verified_inputs run 844 rebuilt
    verified_inputs count-run 1633 count
    verified_inputs delta-run 1796 delta
    benchmark delta "$archive/run" "$work/expected"
    "$transitions" project delta "$catalog" "$archive/delta-run/package" "$work/expected" \
        "$archive/count-run/package" >"$work/projection"
    if [[ $observe ]]; then
        benchmark delta "$archive/run" "$observe/package" --mutants "$archive/mutants.py"
        (set -C; benchmark seed_timing --prefixes "$archive/seeds/snapshots.csv" >"$observe/prefixes")
        time_release "$archive/delta-run" >"$work/timing"
        benchmark mixes "$archive/delta-run" --delta --fixture >"$work/fixture"
        "$release" observe delta "$work"
    fi
}

project() {
    "$transitions" project "$family" "$catalog" "$package" "$work/expected" "$previous/package"
}

control_run() {
    mutations=${ARCHIVE_MUTATIONS:-$(build_reader archive_mutations)}
    local prepare=carry
    if [[ $pay ]]; then family=payment; prepare=pay; fi
    package=$work/package
    previous=$work/base
    private_copy "$archive/package" "$package"
    private_copy "$base" "$previous"
    benchmark "$prepare" "$previous" "$work/expected"
    project >"$work/projection"
    projection_controls "$family" "$release"
    project >"$work/restored"
    "$release" controls "$family" "$work" >"$work/report"
}

check_run() {
    local run=$archive prior='' flag='' total previous_total=0 prepare=$family
    case $family in
        carry) total=839 ;;
        payment) total=1162; prepare=pay ;;
        room) total=1635; prior=$payment; previous_total=1162; flag=pay ;;
        grouped) total=1633; prior=$archive/room-run; previous_total=1635; flag=room ;;
        count) total=1633; prior=$archive/grouped-run; previous_total=1633; flag=grouped; prepare=count_first ;;
        delta) total=1796; prior=$archive/count-run; previous_total=1633; flag=count ;;
        *) bad ;;
    esac
    if [[ ! $base ]]; then base=$archive/run; run=$archive/$family-run; fi
    freeze_tools
    private_copy "$run" "$work/archive"
    private_copy "$base" "$work/base"
    package=$work/archive/package
    previous=$work/base
    release_inputs "$previous" 844 >"$work/baseline"
    release_inputs "$work/archive" "$total" >"$work/manifest"
    if [[ $prior ]]; then
        previous=$work/previous
        private_copy "$prior" "$previous"
        release_inputs "$previous" "$previous_total" >"$work/previous-manifest"
        benchmark mixes "$previous" "--$flag" --check-inputs >"$work/previous-linked"
        benchmark mixes "$work/archive" "--$family" --check-inputs >"$work/linked"
        benchmark mixes "$work/archive" "--$family" --fixture >"$work/fixture"
        if [[ $family == room ]]; then
            benchmark pay "$work/base" "$work/expected-payment"
            "$transitions" project payment "$catalog" "$previous/package" "$work/expected-payment" \
                "$work/base/package" >"$work/payment"
        fi
    fi
    benchmark "$prepare" "$work/base" "$work/expected"
    project >"$work/projection"
    time_release "$work/archive" >"$work/timing"
    replay_release "$total"
    "$release" report "$family" "$work" >"$work/report"
}

if [[ $controls && $mode == run ]]; then
    count_init
    release=${BATCH_RELEASE:-$(build_reader batch_release)}
else
    release_init
fi
case $mode in
    count-source) count_source; exit ;;
    delta-source) delta_source; exit ;;
esac
family=${variant:-carry}
transitions=${GOAL_TRANSITIONS:-$(build_reader goal_transitions)}
if [[ $controls ]]; then control_run; else check_run; fi
if [[ $output ]]; then (set -C; cat "$work/report" >"$output"); fi
if [[ $variant ]]; then "$release" summary "$family" "$work"; else cat "$work/report"; fi
