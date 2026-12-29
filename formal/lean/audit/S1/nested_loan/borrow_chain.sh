#!/usr/bin/env bash
# Observe ranked nested borrows, replay proof sources or audit a saved bundle.
set -euo pipefail
s1=$(cd "$(dirname "$0")/.." && pwd -P)
root=$(cd "$s1/../../../.." && pwd -P)
lean=$(cd "$s1/../.." && pwd -P)
usage() {
    cat <<'HELP'
usage: bash borrow_chain.sh [--audit chain|sequence|gate|indices|archive]
        [--release | --bundle DIR] [--dispatch DIR] [--save DIR]
        [--kamotsu PATH] [--report FILE] [--jobs N] [--compiler-sha256 DIGEST]
--bundle DIR    Check saved source, Core and inventory triples in DIR/s1
--dispatch DIR  Read Dispatch and Conflict from this directory in bundle mode
--save DIR      Save newly observed triples to a new directory
--release       Compile the Rust observer in release mode
--kamotsu PATH  Check releases or measure live indexed coverage
--report FILE   Write the ordered inventory to a new file
--jobs N        Bound concurrent Lean and leanchecker pairs, from 1 to 8
--compiler-sha256 DIGEST  Override the default digest for offline archive checks
HELP
}
invalid() { echo "$*" >&2; usage >&2; exit 2; }
scope=chain release=0 offline=0 bundle= dispatch= save= report= jobs= verify=0 compiler=
while (( $# )); do
    case "$1" in
        --help|-h) usage; exit 0 ;;
        --release) release=1; shift; continue ;;
        --*=*) key=${1%%=*}; value=${1#*=} ;;
        --audit|--bundle|--dispatch|--save|--report|--jobs|--compiler-sha256|--kamotsu)
            [[ $# -ge 2 && $2 != --* ]] || invalid "Missing value after $1"
            key=$1 value=$2; shift ;;
        *) invalid "Unknown option $1" ;;
    esac
    [[ $value ]] || invalid "Missing value after $key"
    case "$key" in
        --audit) scope=$value ;;
        --bundle) bundle=$value ;;
        --dispatch) dispatch=$value ;;
        --save) save=$value ;;
        --report) report=$value ;;
        --jobs) jobs=$value ;;
        --compiler-sha256) compiler=$value ;;
        --kamotsu) KAMOTSU=$value; verify=1 ;;
        *) invalid "Unknown option $key" ;;
    esac
    shift
done
if [[ $bundle ]] && (( release )); then invalid '--release and --bundle exclude each other'; fi
if [[ $jobs ]]; then
    [[ $jobs =~ ^0*[1-8]$ ]] || invalid 'jobs must be in 1..8'
    jobs=$((10#$jobs))
fi
case "$scope" in
    archive)
        [[ $bundle && ! $dispatch && $verify == 0 && ! $save && ! $report && ! $jobs ]] \
            || invalid '--audit archive accepts --bundle and an optional --compiler-sha256'
        offline=1 ;;
    indices)
        [[ $report && $verify == 1 ]] || invalid '--audit indices requires --kamotsu and --report'
        [[ $release == 0 && ! $jobs ]] || invalid '--release and --jobs apply to Lean audits only' ;;
    chain|sequence|gate) ;;
    *) invalid 'Unknown audit' ;;
esac
if [[ $compiler && $scope != archive ]]; then invalid '--compiler-sha256 requires --audit archive'; fi
if [[ $dispatch && (! $bundle || $scope != chain) ]]; then invalid '--dispatch requires --bundle and --audit chain'; fi
jobs=${jobs:-2}
if [[ $scope != indices ]] && (( ! offline )); then
    version=$(<"$lean/lean-toolchain")
    version=${version##*:v}
    actual=$(lean --version)
    [[ $actual == "Lean (version $version,"* ]] || { echo "expected Lean $version" >&2; exit 1; }
fi
base=$(mktemp -d "${TMPDIR:-/tmp}/s1-borrow-chain.XXXXXXXX")
base=$(cd "$base" && pwd -P)
work=$base
trap 'rm -r "$base"' EXIT
directory="$work/lean"
mkdir "$directory"
source "$s1/production/operations.sh"
source "$s1/production/replay.sh"
source "$s1/production/loans.sh"
source "$s1/production/borrow.sh"
if (( ! verify )) && [[ ${S1_PRODUCTION_DRIVER:-} && ${S1_LOAN_OBSERVER:-} ]]; then
    driver=$S1_PRODUCTION_DRIVER
    prelude="$lean/Makoto/Prelude.lean"
else
    production_init
fi
loans_init
digest=-
if (( offline )); then
    digest=${compiler:-397fa13b7835d1847ee53d1553a181b15cdf76d772ef35d3f4295d0febeae3c3}
    borrow_archive
    exit 0
fi
if (( verify )); then
    digest=$(compiler_digest)
    if [[ $scope == indices ]]; then kind=coverage; else kind=releases; fi
    echo "Checking native $kind with compiler SHA256 $digest"
fi
if [[ ! $bundle ]]; then loan_observer; fi
if [[ $scope == indices ]]; then borrow_indices; else borrow_batch; fi
if (( verify )); then
    [[ $(compiler_digest) == "$digest" ]] || { echo 'compiler changed during audit' >&2; exit 1; }
fi
if [[ $report ]]; then
    (set -C; cat "$work/report" > "$report")
fi
