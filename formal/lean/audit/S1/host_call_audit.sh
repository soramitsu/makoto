#!/bin/sh
# Select the release inputs and run the native host checks with Lean.
set -eu
set -f
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
native=$(CDPATH='' cd -- "$here/../../../native" && pwd)
host_pkg=$native/s1_host
package=$native/s1_package
fail() { echo "$*" >&2; exit 2; }
usage() {
    echo 'Usage: sh host_call_audit.sh JOB --work NEW [--jobs N] --ARG PATH ...'
    echo 'Pass each listed argument as --NAME PATH. A question mark marks an optional argument.'
    echo 'The echo-wake job uses two workers and takes no --jobs option.'
    cat "$host_pkg/jobs"
}
case "${1:-}" in --help|-h) usage; exit 0;; '') usage >&2; exit 2;; esac
task=$1
shift
work='' inputs='' checked='' reviewed='' provider='' jobs=2
questions='' static='' parent='' calls_dir='' finite='' services=''
flags=''
while [ "$#" -gt 0 ]; do
    case "$1" in --help|-h) usage; exit 0;; esac
    [ "$#" -ge 2 ] && [ -n "$2" ] || fail "missing value for $1"
    flags="$flags ${1#--}"
    case "$1" in
        --work) work=$2;;
        --jobs) jobs=$2;;
        --checked) checked=$2;;
        --reviewed) reviewed=$2;;
        --provider) provider=$2;;
        --inputs) inputs=$2;;
        --questions) questions=$2;;
        --proof) proof=$2;;
        --compiler) compiler=$2;;
        --static) static=$2;;
        --calls) calls_dir=$2;;
        --stack) stack=$2;;
        --finite) finite=$2;;
        --services) services=$2;;
        --pending) pending=$2;;
        --claims) claims=$2;;
        --shared) shared=$2;;
        --contracts) contracts=$2;;
        --records|--composition) records=$2;;
        --owners) owners=$2;;
        --workers) worker_tree=$2;;
        --setup) setup=$2;;
        --dispatch) dispatch=$2;;
        --clock) clock=$2;;
        --ports) ports=$2;;
        --transfer) transfer=$2;;
        --stats) stats=$2;;
        --boundaries) boundaries=$2;;
        --network) network=$2;;
        --service) service=$2;;
        --schedule) schedule=$2;;
        --inner) inner=$2;;
        --turn) turn=$2;;
        --parent) parent=$2;;
        *) fail "unknown option $1";;
    esac
    shift 2
done
case "$jobs" in ''|*[!0-9]*) fail '--jobs must be positive';; esac
[ "$jobs" -gt 0 ] || fail '--jobs must be positive'
[ -n "$work" ] || fail '--work is required'
job=$(mktemp -d)
trap 'rm -rf "$job"' EXIT
trap 'exit 1' HUP INT TERM
job=$(CDPATH='' cd -- "$job" && pwd -P)
# shellcheck source=formal/native/s1_host/common.sh
. "$host_pkg/common.sh"
if [ -z "${S1_HOST:-}" ]; then S1_HOST=$(build_driver s1_host); fi
printf '%s\n' "$flags" >"$job/flags"
kind=$(host options "$host_pkg/jobs" "$task" "$job/flags") || fail "invalid arguments for $task, see --help"
if [ -n "$questions" ]; then inputs=$questions/inputs; fi
if [ -z "${S1_CALLS:-}" ]; then S1_CALLS=$(build_driver s1_calls); fi
if [ -z "${S1_PACKAGE:-}" ]; then S1_PACKAGE=$(build_driver s1_package); fi
if [ -n "$reviewed" ]; then
    if [ -z "${S1_CONTRACTS:-}" ]; then S1_CONTRACTS=$(build_driver s1_contracts); fi
    if [ -z "${S1_GOALS:-}" ]; then S1_GOALS=$(build_driver s1_goals); fi
fi
case "$kind:$task" in
    subset:*|contracts:*|scheduler:task-levels) if [ -z "${S1_COMPARISON:-}" ]; then S1_COMPARISON=$(build_driver s1_comparison); fi;;
esac
export S1_CALLS S1_HOST S1_PACKAGE S1_COMPARISON S1_CONTRACTS S1_GOALS
case "$kind" in
    subset|tables) ;;
    *) calls plan "$task" >"$job/plan";;
esac
case "$kind" in
    subset)
        # shellcheck source=formal/native/s1_host/subset.sh
        . "$host_pkg/subset.sh";;
    service|host|wake)
        # shellcheck source=formal/native/s1_host/services.sh
        . "$host_pkg/services.sh";;
    heap|reserve)
        # shellcheck source=formal/native/s1_host/heap.sh
        . "$host_pkg/heap.sh";;
    contracts)
        # shellcheck source=formal/native/s1_host/contracts.sh
        . "$host_pkg/contracts.sh";;
    owners)
        . "$host_pkg/scheduler.sh"
        task_owners;;
    program|extend|tables|scheduler)
        # shellcheck source=formal/native/s1_host/echo.sh
        . "$host_pkg/echo.sh";;
    *) fail "unknown host job $task";;
esac
