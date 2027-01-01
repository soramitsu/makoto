#!/usr/bin/env bash
# A fresh run compiles only the pinned kernel.c and the Makoto driver. The
# measured image and retained reports are inspected as data.
source "$(dirname "${BASH_SOURCE[0]}")/reservation_host.sh"
source "$(dirname "${BASH_SOURCE[0]}")/measured_sources.sh"

projection_init() {
    reservation_init
    CAPTURE_ROWS=${CAPTURE_ROWS:-$(build_reader capture_rows)}
    PROJECTION_INPUTS=${PROJECTION_INPUTS:-$(build_reader projection_inputs)}
    mkdir "$work/original"
    "$CAPTURE_ROWS" snapshot "$run" "$work/original" >/dev/null
    "$CAPTURE_ROWS" metadata >"$work/tools"
}

projection_sources() {
    "$PROJECTION_INPUTS" sources "$1" "$work/original" >"$work/hashes"
}

projection_code() {
    local stage=$1 program=$2 selectors=$here/projection_inputs/$1.json
    [[ -f $program && ! -L $program ]] || { echo 'missing or indirect observation image' >&2; return 1; }
    MAKOTO_IMAGE_READER=${MAKOTO_IMAGE_READER:-$(build_reader image)}
    if [[ $stage == bridge ]]; then selectors=$here/bounded_words/previous.json; fi
    "$MAKOTO_IMAGE_READER" code "$program" "$selectors" >"$work/$stage.code"
    "$PROJECTION_INPUTS" code "$stage" "$work/$stage.code" >"$work/$stage.normalized"
}

projection_report() {
    local stage=$1
    projection_sources "$stage"
    if [[ $stage == bridge ]]; then
        reader=${BRIDGE_CALLS:-$(build_reader bridge_calls)}
        projection_code bridge "$run/measure"
        "$reader" report >"$work/prediction"
    else
        reader=${LIFETIME_EVENTS:-$(build_reader lifetime_events)}
        "$reader" expected >"$work/prediction"
    fi
    "$PROJECTION_INPUTS" report "$stage" "$work/hashes" "$work/tools" "$work/prediction" >"$work/report"
}

projection_execute() {
    local requests=releases
    if [[ $1 == bridge ]]; then requests=calls; fi
    measured_compile "$work/original" observe --observe
    "$reader" inputs >"$work/stdin"
    "$reader" outputs >"$work/stdout"
    "$work/original/observe" "$requests" "$work/stdin" >"$work/actual"
    cmp "$work/stdout" "$work/actual"
    fresh_record "$work/report" "$work/actual" "$work/original/kernel.o" >"$work/fresh"
}

projection_labels() {
    if [[ $1 == bridge ]]; then
        "$PROJECTION_INPUTS" code-controls bridge "$work/bridge.code" >"$work/bits"
        "$reader" controls "$work/report" "$work/record" >"$work/edits"
        "$PROJECTION_INPUTS" labels "$work/bits" "$work/edits" >"$work/labels"
    else
        "$reader" controls "$work/report" "$work/record" >"$work/labels"
    fi
}

projection_audit() {
    if [[ $1 == bridge ]]; then
        "$reader" audit "$work/record" >"$work/audit"
    else
        "$reader" inputs >"$work/stdin"
        "$reader" outputs >"$work/stdout"
        "$reader" audit "$work/record" "$work/stdin" "$work/stdout" >"$work/audit"
    fi
    cmp "$work/report" "$work/record"
    "$PROJECTION_INPUTS" summary archive "$work/audit"
}

projection_observe() {
    local stage=$1 run= mode= path= controls=no result=summary reader
    shift
    while (( $# )); do
        case $1 in
            --run=*|--report=*|--output=*|--archive=*) set -- "${1%%=*}" "${1#*=}" "${@:2}"; continue ;;
            --run) [[ $# -ge 2 && ! $run ]] || return 2; run=$2; shift ;;
            --report|--output|--archive)
                [[ $# -ge 2 && ! $mode ]] || return 2
                mode=${1#--}; path=$2; shift ;;
            --controls) controls=yes ;;
            --labels|--checked|--audit) [[ $result == summary ]] || return 2; result=${1#--} ;;
            -h|--help)
                echo "usage: bash ${stage}_probe.sh --run DIR (--report FILE | --output NEW) [--controls]"
                if [[ $stage == lifetime ]]; then echo '       bash lifetime_probe.sh --archive DIR'; fi
                return ;;
            *) return 2 ;;
        esac
        shift
    done
    [[ $mode && $path ]] || return 2
    if [[ $mode == archive ]]; then
        [[ $stage == lifetime && ! $run && $controls == no && $result == summary ]] || return 2
        run=$path/bridge/push/refill/boundary/projection/seeded/capture/stack/caller/arm/validation/delta-run
        path=$path/lifetime.json
        result=audit
    fi
    [[ $run ]] || return 2
    if [[ $mode == output ]]; then
        [[ ! -e $path && ! -L $path && $result == summary ]] || return 2
    else
        [[ -f $path && ! -L $path ]] || { echo 'missing or indirect report' >&2; return 1; }
    fi
    projection_init
    projection_report "$stage"
    if [[ $mode == output ]]; then
        projection_execute "$stage"
        cp "$work/report" "$work/record"
    else
        cat <"$path" >"$work/record"
        if [[ $result == audit ]]; then projection_audit "$stage"; return; fi
        cmp -s "$work/report" "$work/record" || { echo "changed $stage report" >&2; return 1; }
    fi
    if [[ $result == checked ]]; then cat "$work/report"; return; fi
    if [[ $controls == yes || $result == labels ]]; then
        projection_labels "$stage"
        if [[ $result == labels ]]; then cat "$work/labels"; return; fi
        "$PROJECTION_INPUTS" summary "$stage-controls" "$work/labels"
    fi
    if [[ $mode == output ]]; then (set -C; cat "$work/fresh" >"$path"); fi
    "$PROJECTION_INPUTS" summary "$stage" "$work/prediction"
}
