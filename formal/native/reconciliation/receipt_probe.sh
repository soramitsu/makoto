#!/usr/bin/env bash
# Build the independently written, hash-pinned Makoto interpreters.
# Their inputs are records inspected by Makoto, with no executable code
# or build scripts from the archive.
set -euo pipefail
source "$(dirname "${BASH_SOURCE[0]}")/linked_image.sh"

seed_prepare() {
    cp "$here/seed_probe.mkt" "$work/seed.mkt"
    "$SEED_WORDS" inputs "$work/spans" "$work/seed.mkt" >"$work/binary"
}

seed_execute() {
    local n
    sh "$here/receipt_build.sh" seed "$work/seed" "$work/seed.mkt"
    "$work/seed" <"$work/binary" >"$work/trace"
    "$SEED_WORDS" trace "$work/trace" >"$work/report"
    dd if="$work/trace" of="$work/sample" bs=10752 count=1 2>/dev/null
    "$SEED_WORDS" sample "$work/sample" >/dev/null
    for ((n=0;n<17;n++)); do
        "$SEED_WORDS" edit "$work/binary" "$n" >"$work/changed"
        if "$work/seed" --sample <"$work/changed" >"$work/out" 2>"$work/log"; then
            "$SEED_WORDS" mismatch "$work/binary" "$n" "$work/out" "$work/sample" >/dev/null
        else
            "$SEED_WORDS" diagnostic "$work/binary" "$n" "$work/log" "$work/sample" >/dev/null
        fi
    done
}

probe_edits() {
    local name=$1 prefix=$2 n
    shift 2
    local binary=$work/$name.input program=$work/$name
    "$program" "$@" <"$binary" >"$work/sample"
    "$REFILL_WORDS" "${prefix}sample" "$work/sample" >/dev/null
    "$REFILL_WORDS" "${prefix}stage-edits" "$binary" "$work" >"$work/jobs"
    while read -r n; do
        if "$program" "$@" <"$work/$n.input" >/dev/null 2>"$work/log"; then
            echo "accepted $name input edit $n" >&2
            return 1
        fi
        "$REFILL_WORDS" "${prefix}diagnostic" "$work/log" "$work/$n.reason" >/dev/null
    done <"$work/jobs"
}

receipt_prepare() {
    local name=$1
    cp "$here/refill_probe.mkt" "$work/generator.mkt"
    "$REFILL_WORDS" inputs "$work/generator.json" "$work/generator.mkt" >"$work/generator.input"
    if [[ $name == push ]]; then
        cp "$here/push_probe.mkt" "$work/push.mkt"
        "$REFILL_WORDS" push-inputs "$work/push.json" "$work/push.mkt" >"$work/push.input"
    fi
}

receipt_execute() {
    local name=$1
    sh "$here/receipt_build.sh" refill "$work/generator" "$work/generator.mkt"
    if [[ $name == push ]]; then
        sh "$here/receipt_build.sh" push "$work/push" "$work/push.mkt"
        probe_edits push push-
    else
        probe_edits generator '' --sample
    fi
    "$work/generator" <"$work/generator.input" >"$work/trace"
    "$REFILL_WORDS" trace "$work/trace" >"$work/generated"
    if [[ $name == push ]]; then
        "$work/push" "$work/trace" <"$work/push.input" >"$work/columns"
        "$REFILL_WORDS" push-trace "$work/generated" "$work/columns" >"$work/report"
    else
        mv "$work/generated" "$work/report"
    fi
}

receipt_probe() {
    local name=$1 image='' output='' report='' refill='' prefix='' suffix=''
    shift
    if [[ $name == push ]]; then prefix=push-; fi
    while (( $# )); do
        case $1 in
            -h|--help)
                echo "usage: bash ${name}_probe.sh --image FILE (--report FILE | --output NEW) [--controls]"
                if [[ $name == push ]]; then echo '       [--refill REPORT]'; fi
                return ;;
            --controls) suffix=-controls; shift; continue ;;
            --*=*) set -- "${1%%=*}" "${1#*=}" "${@:2}" ;;
        esac
        [[ $# -ge 2 && $2 && $2 != --* ]] || return 2
        case $1 in
            --image) image=$2 ;;
            --report) report=$2 ;;
            --output) output=$2 ;;
            --refill) [[ $name == push ]] || return 2; refill=$2 ;;
            *) return 2 ;;
        esac
        shift 2
    done
    [[ $image && ( ( $output && ! $report ) || ( $report && ! $output ) ) ]] || return 2
    if [[ $output && ( -e $output || -L $output ) ]]; then
        echo 'choose a new output file' >&2
        return 2
    fi
    reservation_init
    MAKOTO_IMAGE_READER=${MAKOTO_IMAGE_READER:-$(receipt_reader image)}
    BOUNDARY_BINDINGS=${BOUNDARY_BINDINGS:-$(receipt_reader boundary_bindings)}
    linked_snapshot "$image"
    REFILL_WORDS=${REFILL_WORDS:-$(receipt_reader refill_words)}
    linked_read refill report >"$work/generator.json"
    if [[ $name == push ]]; then linked_read push report >"$work/push.json"; fi
    receipt_prepare "$name"
    if [[ $output ]]; then
        receipt_execute "$name"
    else
        cp "$report" "$work/report"
    fi
    "$REFILL_WORDS" "${prefix}summary${suffix}" "$work/report" >"$work/summary"
    if [[ $refill ]]; then
        cp "$refill" "$work/prior"
        "$REFILL_WORDS" summary "$work/prior" >/dev/null
        "$REFILL_WORDS" push-compare "$work/report" "$work/prior" >/dev/null
    fi
    if [[ $output ]]; then (set -C; cat "$work/report" >"$output"); fi
    cat "$work/summary"
}

# The measured probes validate the source closure or original executable
# before accepting a retained report. A fresh execution writes its result
# only after the local checker has accepted the complete trace.
measured_probe() {
    local kind=$1 run='' report='' output='' suffix='' independent=0 checker mode=summary
    local capture_root
    shift
    while (( $# )); do
        case $1 in
            -h|--help)
                echo "usage: bash ${kind}_probe.sh --run DIR (--report FILE | --output NEW) [--independent] [--controls]"
                return ;;
            --controls) suffix=-controls; shift; continue ;;
            --independent) independent=1; shift; continue ;;
            --labels|--checked) mode=${1#--}; shift; continue ;;
            --*=*) set -- "${1%%=*}" "${1#*=}" "${@:2}" ;;
        esac
        [[ $# -ge 2 && $2 && $2 != --* ]] || return 2
        case $1 in
            --run) run=$2 ;;
            --report) report=$2 ;;
            --output) output=$2 ;;
            *) return 2 ;;
        esac
        shift 2
    done
    [[ $run && ( ( $output && ! $report ) || ( $report && ! $output ) ) ]] || return 2
    [[ $mode == summary || ( $report && ! $suffix ) ]] || return 2
    if [[ $output && ( -e $output || -L $output ) ]]; then
        echo 'choose a new output file' >&2
        return 2
    fi
    reservation_init
    if [[ $kind == seed ]]; then
        [[ -f $run/measure && ! -L $run/measure ]] || { echo 'missing measured executable' >&2; return 1; }
        cp "$run/measure" "$work/measure"
        SEED_WORDS=${SEED_WORDS:-$(receipt_reader seed_words)}
        checker=$SEED_WORDS
        "$checker" measure "$work/measure" >/dev/null
        MAKOTO_IMAGE_READER=${MAKOTO_IMAGE_READER:-$(receipt_reader image)}
        "$MAKOTO_IMAGE_READER" text "$work/measure" "$here/seed_words/spans.json" >"$work/spans"
        seed_prepare
        if [[ $output ]]; then seed_execute; fi
    else
        CAPTURE_ROWS=${CAPTURE_ROWS:-$(build_reader capture_rows)}
        checker=$CAPTURE_ROWS
        if [[ $output ]]; then
            capture_sources "$run"
            capture_root=$work/sources
            capture_execute
        else
            # Reading an archive never needs a build tree. The controls
            # independently pin every source again before editing its bytes.
            capture_root=$run
            "$checker" inputs "$capture_root" >/dev/null
        fi
    fi
    if [[ $report ]]; then cp "$report" "$work/report"; fi
    if [[ $kind == capture && $suffix ]]; then
        "$checker" summary-controls "$work/report" "$capture_root" >"$work/summary"
    else
        "$checker" "summary$suffix" "$work/report" >"$work/summary"
    fi
    if (( independent )); then
        "$checker" report >"$work/independent"
        if [[ $kind == seed ]]; then
            "$checker" reproduces "$work/independent" "$work/report" >/dev/null
        else
            cmp "$work/report" "$work/independent"
        fi
    fi
    if [[ $output && $kind == capture ]]; then
        (set -C; cat "$work/record" >"$output")
    elif [[ $output ]]; then
        (set -C; cat "$work/report" >"$output")
    fi
    case $mode in
        checked) cat "$work/report" ;;
        labels)
            if [[ $kind == seed ]]; then "$checker" controls "$work/report"
            else "$checker" labels "$work/report" "$capture_root"
            fi ;;
        summary) cat "$work/summary" ;;
    esac
}
