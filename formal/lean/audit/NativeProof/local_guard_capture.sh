#!/usr/bin/env bash
# Replay live observer streams and produce inputs for the independent
# descriptor, assignment, guard, caller and evaluation readers.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
usage() {
    cat <<'EOF'
usage: bash local_guard_capture.sh --history DIR [--sanitize]
    [--output-controls | --submission-controls] [--all-swaps]
    [--readback | --sites | --live-plain DIR | --live-observed DIR]
    [--variants guard|lookup|predicates|caller]
    [--origin-records DIR | --compare-report FILE | --stage-reports DIR [--with-guards]]
    [--assignments | --branches [--write FILE | --check FILE]] [--observe]

Choose one action. Without an action, check guards in all three layouts.
EOF
}
invalid() { usage >&2; exit 2; }
history= action= target= file= index=
sanitize=0 readback=0 swaps=0 observe=0 guards=0 check_sites=0
while (( $# )); do
    case $1 in
        --history) [[ $# -ge 2 && -d $2 ]] || invalid
            history=$(cd "$2" && pwd -P)
            shift ;;
        --sanitize) sanitize=1 ;;
        --all-swaps) swaps=1 ;;
        --observe) observe=1 ;;
        --with-guards) guards=1 ;;
        --write|--check)
            [[ $# -ge 2 && ! $file ]] || invalid
            file=$1 index=$2
            if [[ $index != /* ]]; then index=$PWD/$index; fi
            shift ;;
        --output-controls|--submission-controls|--readback|--sites|--assignments|--branches)
            [[ ! $action ]] || invalid
            action=$1 ;;
        --variants|--live-plain|--live-observed|--origin-records|--compare-report|--stage-reports)
            [[ $# -ge 2 && ! $action ]] || invalid
            action=$1 target=$2
            case $action in
                --variants) case $target in guard|lookup|predicates|caller) ;; *) invalid ;; esac ;;
                --compare-report) if [[ $target != /* ]]; then target=$PWD/$target; fi ;;
                *) target=$(cd "$target" && pwd -P) ;;
            esac
            shift ;;
        --help|-h) usage; exit 0 ;;
        *) invalid ;;
    esac
    shift
done
[[ $history && ( ! $file || $action == --branches ) ]] || invalid
[[ $swaps == 0 || $action == --output-controls || $action == --submission-controls ]] || invalid
case $action in --sites|--readback|--submission-controls|--live-*) readback=1 ;; esac
work=$(mktemp -d "${TMPDIR:-/tmp}/table-guards.XXXXXXXX")
work=$(cd "$work" && pwd -P)
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
. "$here/arena_inputs/observe.sh"
. "$here/arena_inputs/headers.sh"
. "$here/arena_inputs/guards.sh"
if [[ $action == --compare-report ]]; then
    build_capture_tool arena_inputs ARENA_INPUTS
    timeline=$work/timeline
    "$ARENA_INPUTS" timeline "$target" > "$timeline"
    if [[ -s $timeline ]]; then
        build_capture_tool observer_stream OBSERVER_STREAM
        "$OBSERVER_STREAM" swaps "$timeline" >/dev/null
    fi
    if (( !observe )); then exit 0; fi
fi
capture_tools
branch_tools
case $action in
    --output-controls|--submission-controls) order_controls ;;
    --stage-reports) stage_reports ;;
    --sites)
        . "$here/table_inputs/replay.sh"
        site_tools
        check_sites=1
        capture_history ;;
    --assignments|--branches) assignment_controls ;;
    --live-plain|--live-observed) live_capture ;;
    --variants)
        case $target in
            predicates) both_builds predicate_controls ;;
            caller) both_builds caller_controls ;;
            guard) both_builds guard_variant ;;
            lookup) both_builds lookup_variants ;;
        esac ;;
    --origin-records)
        capture_headers
        for layout in System Reuse Fresh; do
            "$ARENA_INPUTS" record "$work/headers/$layout/record" \
                'calls cleanup locals results transfers' > "$target/$layout"
        done ;;
    --compare-report) both_builds check_report ;;
    *) capture_history ;;
esac
