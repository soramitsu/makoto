#!/usr/bin/env bash
# Use a single checkout-built driver for an entire observation or release.
set -euo pipefail
s1=$(cd "$(dirname "$0")" && pwd -P)
root=$(cd "$s1/../../../.." && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/s1-production.XXXXXXXX")
work=$(cd "$work" && pwd -P)
trap 'rm -r "$work"' EXIT
source "$s1/production/operations.sh"
if [[ ${1:-} == compile ]]; then
    [[ $# == 6 ]] || exit 2
    source_path=$(cd "$(dirname "$2")" && pwd -P)/$(basename "$2")
    output_path=$(cd "$(dirname "$3")" && pwd -P)/$(basename "$3")
    compile_observer "$source_path" "$output_path" "$4" "$5" "$6"
    exit
fi
if [[ ${1:-} == gate && ${S1_PRODUCTION_DRIVER:-} && ${S1_LOAN_OBSERVER:-} ]]; then
    driver=$S1_PRODUCTION_DRIVER
    prelude="$s1/../../Makoto/Prelude.lean"
else
    production_init
fi
case "${1:-}" in
    gate)
        [[ $# == 4 ]] || exit 2
        lean=$(cd "$s1/../.." && pwd -P)
        source "$s1/production/loans.sh"
        source "$s1/production/replay.sh"
        source "$s1/production/borrow.sh"
        borrow_gate "$2" "$3" "$4" ;;
    prepare|replay|audit)
        [[ $# == 5 && $5 =~ ^[1-9][0-9]{0,8}$ ]] || exit 2
        source "$s1/production/replay.sh"
        lean=$(cd "$s1/../.." && pwd -P)
        directory=$(cd "$2" && pwd -P)
        jobs=$5
        case "$1" in
            prepare)
                cp "$3" "$work/support"
                cp "$4" "$work/modules"
                : > "$work/generated"
                prepare_modules ;;
            replay)
                cp "$3" "$work/support"
                replay_group "$4" "$jobs" ;;
            audit)
                "$driver" audit "$3" "$4" > "$work/Audit.lean"
                cp "$work/Audit.lean" "$directory/"
                replay Audit
                count=$(grep -c '^run_cmd ' "$work/Audit.lean")
                echo "Replayed all modules and audited the assumptions of $count conclusions." ;;
        esac ;;
    generate)
        [[ $# == 7 ]] || exit 2
        source "$s1/production/generate.sh"
        generate "$2" "$3" "$4" "$5" "$6" "$7" ;;
    check)
        [[ $# == 3 ]] || exit 2
        check_source "$2" "$3" ;;
    observe)
        [[ $# == 8 ]] || exit 2
        observer=$2
        observe_case "$3" "$4" "$5" "$6" "$7" "$8" ;;
    verify)
        [[ $# == 5 ]] || exit 2
        verify_release "$2" "$3" "$4" "$5" ;;
    retain)
        [[ $# == 2 ]] || exit 2
        printf '[]' >"$work/open"
        cold_jobs=1 verify_release "$2" "$2/definitions.txt" "$work/open" pure "$2"
        [[ -f $2/locked/Kamotsu.lock ]] ;;
    *)
        cat >&2 <<'HELP'
usage: bash production.sh generate FAMILY OUT RELEASE CONTROLS VERIFY ROOT
       bash production.sh compile SOURCE EXE ROOT RELEASE MODE
       bash production.sh observe OBSERVER OUT SOURCE SPEC MODE COUNT DEFINITIONS
       bash production.sh verify OBSERVATION DEFINITIONS OPEN_IDS CAPABILITY
       bash production.sh retain OBSERVATION
       bash production.sh check SOURCE EXPECTED
       bash production.sh gate BUNDLE ROOTS OUTPUT_DIRECTORY
       bash production.sh prepare|replay OUT SUPPORT MODULES JOBS
       bash production.sh audit OUT IMPORTS CONCLUSIONS JOBS
HELP
        exit 2 ;;
esac
