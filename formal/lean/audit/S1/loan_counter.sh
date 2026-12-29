#!/usr/bin/env bash
set -euo pipefail
usage() {
    echo 'Usage: bash loan_counter.sh FOLDER [--kamotsu FILE --observer FILE]'
    echo '       [--interpreter] [--trace FILE] [--report FILE]'
}
bad() { usage >&2; exit 2; }
folder='' compiler='' observer='' report='' trace='' interpreter=0
while (( $# )); do
    case $1 in
        -h|--help) usage; exit 0 ;;
        --interpreter) interpreter=1 ;;
        --kamotsu|--observer|--report|--trace)
            [[ $# -ge 2 && $2 && $2 != --* ]] || bad
            case $1 in
                --kamotsu) compiler=$2 ;;
                --observer) observer=$2 ;;
                --report) report=$2 ;;
                --trace) trace=$2 ;;
            esac
            shift ;;
        -*) bad ;;
        *) [[ ! $folder ]] || bad; folder=$1 ;;
    esac
    shift
done
[[ $folder ]] || bad
if [[ ( $compiler && ! $observer ) || ( $observer && ! $compiler ) ]]; then
    echo 'Supply both local release tools.' >&2
    exit 1
fi
location=$(cd "$(dirname "$0")" && pwd -P)
# shellcheck source=open_cases/host.sh
source "$location/open_cases/host.sh"
if [[ $compiler ]]; then freeze "$compiler" "$observer"; fi
production
: >"$job/refused"
: >"$job/execution"
if [[ $compiler ]]; then
    build_case "$s1/LoanCounter.mkt" "$job/assembly"
    controls "$job" "$job/assembly/locked" counter "$job/assembly/main.mkt"
    copy_case "$job/assembly" "$folder"
fi
identity "$folder" "$s1/LoanCounter.mkt" 24 counter >"$job/id"
if ((interpreter)); then
    (cd "$root" && sh "$s1/../NativeProof/interpreter_driver.sh" \
        "$job" "$s1/loan_counter.rs" "$job/counter")
    "$job/counter" "$folder/core.json" >"$job/raw"
elif [[ $trace ]]; then
    cp "$trace" "$job/raw"
fi
if [[ -f $job/raw ]]; then
    "$driver" action trace "$job/raw"
    if [[ -z ${S1_LOAN_DRIVER:-} ]]; then
        sh "$s1/loan_cases/build.sh" "$job/loan"
        S1_LOAN_DRIVER=$job/loan/target/debug/s1_loan_cases
    fi
    "$S1_LOAN_DRIVER" trace "$job/raw" >"$job/execution"
    if ((interpreter)) && [[ $trace ]]; then
        (set -C; cat "$job/raw" >"$trace")
    fi
fi
"$driver" action summary "$job/id" "$job/execution" "$job/refused" >"$job/summary"
if [[ $report ]]; then cp "$job/summary" "$report"; fi
cat "$job/summary"
