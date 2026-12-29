#!/usr/bin/env bash
# Launch independent compiler processes and publish only a complete report.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
usage() {
    cat <<'EOF'
Usage: bash search.sh --compiler KAMOTSU --family FAMILY --seeds FIRST END
                      [--driver MAKOTOC] [--jobs N] [--limit SECONDS]
                      [--work DIR] [--report FILE] [--expect-fault]
Families: data, arithmetic, contracts, collections, compiled
The compiled family requires --driver. END is exclusive.
EOF
}
bad() { usage >&2; exit 2; }
compiler='' driver=- family='' first='' end='' work='' report=''
jobs=$(getconf _NPROCESSORS_ONLN 2>/dev/null || printf '1')
limit=60 expect=0
while (($#)); do
    case $1 in
        --compiler) (($# >= 2)) || bad; compiler=$2; shift 2 ;;
        --driver) (($# >= 2)) || bad; driver=$2; shift 2 ;;
        --family) (($# >= 2)) || bad; family=$2; shift 2 ;;
        --seeds) (($# >= 3)) || bad; first=$2; end=$3; shift 3 ;;
        --jobs) (($# >= 2)) || bad; jobs=$2; shift 2 ;;
        --limit) (($# >= 2)) || bad; limit=$2; shift 2 ;;
        --work) (($# >= 2)) || bad; work=$2; shift 2 ;;
        --report) (($# >= 2)) || bad; report=$2; shift 2 ;;
        --expect-fault) expect=1; shift ;;
        --help|-h) usage; exit 0 ;;
        *) bad ;;
    esac
done
case $family in
    compiled) if [[ $driver == - ]]; then echo 'the compiled family needs --driver' >&2; exit 2; fi ;;
    data|arithmetic|contracts|collections) ;;
    *) bad ;;
esac
[[ -n $compiler && -n $first && -n $end && $jobs =~ ^[1-9][0-9]*$ && $limit =~ ^[0-9]+$ ]] || bad
compiler=$(realpath "$compiler")
[[ -f $compiler && -x $compiler ]] || bad
if [[ $driver != - ]]; then
    driver=$(realpath "$driver")
    [[ -f $driver && -x $driver ]] || bad
fi
command -v timeout >/dev/null || { echo 'Search needs timeout on PATH' >&2; exit 2; }
stage=$(mktemp -d "${TMPDIR:-/tmp}/makoto-search.XXXXXXXX")
stage=$(cd "$stage" && pwd -P)
trap 'rm -rf "$stage"' EXIT
trap 'exit 1' HUP INT TERM
if [[ -z $work ]]; then work=$stage/work; fi
mkdir -p -- "$work"
work=$(cd "$work" && pwd -P)
mkdir "$stage/jobs" "$stage/rows"
export KAMOTSU=${KAMOTSU:-$compiler}
runner=$(sh "$here/runner/build.sh" "$stage")
runner=$(realpath "$runner")
"$runner" seeds "$first" "$end" >"$stage/seeds"
generator=$(sh "$here/programs/build.sh" "$stage")
generator=$(realpath "$generator")
(
    cd "$here"
    printf '%s\n' search.sh runner/{build.sh,worker.sh,Kamotsu.toml,package.toml.in,src/*.mkt} \
        programs/{build.sh,Kamotsu.toml,templates/data.mkt.in,src/*.mkt} >"$stage/sources"
    "$runner" identity "$compiler" "$driver" "$stage/sources" >"$stage/identity"
)
if [[ -s $stage/seeds ]]; then
    xargs -P "$jobs" -n 1 bash "$here/runner/worker.sh" "$runner" "$generator" \
        "$family" "$compiler" "$driver" "$limit" "$work" "$stage" <"$stage/seeds"
fi
# Preserve seed order even when jobs finish out of order.
while IFS= read -r seed; do
    cat "$stage/rows/$seed"
done <"$stage/seeds" >"$stage/all"
code=0
"$runner" report "$family" "$first" "$end" "$limit" "$stage/identity" "$stage/all" \
    "$stage/report" "$expect" || code=$?
if ((code > 1)); then exit "$code"; fi
if [[ -n $report ]]; then cp "$stage/report" "$report"; fi
exit "$code"
