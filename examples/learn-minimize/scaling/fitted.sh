#!/bin/sh
# Independent jobs run in numbered directories. Publish the validated
# results in plan order regardless of completion order.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
usage() {
    echo "usage: $0 --summary [FILE.csv[.gz]]"
    echo "       $0 KAMOTSU [--set tune|holdout] [--families LIST] [--cases N] [--jobs N] [--tolerance SHARE]"
    exit "$1"
}
summary='' binary='' which=holdout tolerance=0.05 jobs=8 cases=8
families=quadratic,distance,asymmetric,waves,steps,penalty,rotated,crossed,parabola,needle
while [ "$#" -gt 0 ]; do
    flag=$1
    shift
    case $flag in
        -h|--help) usage 0 ;;
        --summary)
            summary=$here/big/fitted.csv.gz
            case ${1:-} in ''|--*) ;; *) summary=$1; shift ;; esac ;;
        --set|--families|--cases|--jobs|--tolerance)
            [ -n "${1:-}" ] || usage 2 >&2
            case $flag in
                --set) which=$1 ;;
                --families) families=$1 ;;
                --cases) cases=$1 ;;
                --jobs) jobs=$1 ;;
                --tolerance) tolerance=$1 ;;
            esac
            shift ;;
        -*) usage 2 >&2 ;;
        *) [ -z "$binary" ] || usage 2 >&2; binary=$flag ;;
    esac
done
case $which in tune|holdout) ;; *) usage 2 >&2 ;; esac
case $jobs in ''|*[!0-9]*) usage 2 >&2 ;; esac
[ "$jobs" -gt 0 ] || usage 2 >&2
if [ -z "$summary" ] && [ -z "$binary" ]; then usage 2 >&2; fi
work=$(mktemp -d "${TMPDIR:-/tmp}/fitted.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
work=$(CDPATH='' cd "$work" && pwd -P)
if [ -n "$summary" ]; then
    sh "$here/big/fitted_summary/build.sh" "$work"
    case $summary in
        -) cat > "$work/summary.csv" ;;
        *.gz) gzip -dc < "$summary" > "$work/summary.csv" ;;
        *) cat < "$summary" > "$work/summary.csv" ;;
    esac
    "$work/fitted_summary" "$work/summary.csv"
    exit
fi
binary=$(command -v "$binary") || usage 2 >&2
case $binary in /*) ;; *) binary=$PWD/$binary ;; esac
[ -x "$binary" ] || usage 2 >&2
# Live trials still use the checked package toolchain for source fitting.
cp -R "$here/big/fitted/src" "$here/big/fitted/Kamotsu.toml" "$work/"
"${KAMOTSU:-$binary}" --package "$work" build >&2
"$work/target/debug/guide_trial" 0 "$families" "$cases" > "$work/plan"
if [ -s "$work/plan" ]; then
    xargs -n 4 -P "$jobs" "$here/big/fitted/trial.sh" "$work" "$binary" "$which" "$tolerance" < "$work/plan"
fi
printf 'family,dimensions,case,level,search,model,training,training_hit,calls,hit\r\n'
while read -r ordinal rest; do
    cat "$work/$ordinal/trials.csv"
done < "$work/plan"
