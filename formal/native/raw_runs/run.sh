#!/bin/sh
# Coordinate the observers and the Lean processes. The Makoto reader checks
# the source inventories, decodes the events and reconstructs the reports.
set -eu
kind=$1
shift
assets=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
# The observers and generators of all kinds are built from toolchain/.
#   --work NEW       write the generated files and run all Lean comparisons
#   --generated NEW  write them and stop before Lean
#   --archive DIR    check the report of an earlier run without either
# compare.sh compares the generated files with the stored digests each time.
# So a changed interpreter, validator or obligation generator that writes other
# files is refused before Lean starts.
case "$kind" in
    control|data|full|static|goals|calls) ;;
    *) echo "Unknown replay $kind" >&2; exit 1;;
esac
root=$(CDPATH='' cd -- "$assets/../../.." && pwd)
usage() {
    suffix='[--jobs 1|2]'
    if [ "$kind" = data ]; then suffix="$suffix [--parent DIR] [--checked TRUSTED]"; fi
    if [ "$kind" = calls ]; then suffix="$suffix [--family values|loans|slices|vectors]"; fi
    echo "Usage: $kind (--work NEW | --generated NEW | --archive DIR) $suffix"
}
fail() { echo "$*" >&2; exit 1; }
family=values
archive="" work="" generated="" checked="" parent="" jobs=1
while [ "$#" -gt 0 ]; do
    case "$1" in
        --help|-h) usage; exit 0;;
    esac
    [ "$#" -ge 2 ] && [ -n "$2" ] || fail "missing value for $1"
    case "$2" in /*) value=$2;; *) value=$PWD/$2;; esac
    case "$1" in
        --archive) [ -z "$archive" ] || fail 'duplicate archive'; archive=$value;;
        --work) [ -z "$work" ] || fail 'duplicate work'; work=$value;;
        --generated) [ -z "$generated" ] || fail 'duplicate generated'; generated=$value;;
        --jobs) jobs=$2;;
        --family)
            [ "$kind" = calls ] || fail 'unexpected --family'
            case "$2" in values|loans|slices|vectors) family=$2;; *) fail 'unknown family';; esac;;
        --parent) [ "$kind" = data ] || fail 'only data has a parent packet'; parent=$value;;
        --checked) [ "$kind" = data ] || fail 'only data has parent modules'; checked=$value;;
        *) fail "unknown argument $1";;
    esac
    shift 2
done
case "$jobs" in 1|2) ;; *) fail 'expected --jobs 1 or 2';; esac
if [ -n "$archive" ]; then
    [ -z "$work$generated$checked" ] || fail 'expected archive alone'
elif [ -n "$generated" ]; then
    [ -z "$work$parent$checked" ] || fail 'expected generated alone'
    work=$generated
elif [ -z "$work" ]; then
    usage >&2
    exit 1
fi
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ -n "${S1_RAW_RUNS:-}" ]; then
    case $S1_RAW_RUNS in /*) bin=$S1_RAW_RUNS;; *) bin=$PWD/$S1_RAW_RUNS;; esac
else
    cp -R "$assets/Kamotsu.toml" "$assets/src" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    bin=$tmp/target/debug/raw_runs
fi
if [ "$kind" != calls ]; then
    if [ "$kind" = data ] && [ -z "$parent" ]; then parent=$(dirname "${archive:-$work}")/core; fi
    if [ -n "$archive" ]; then
        sh "$assets/compare.sh" "$kind" "$archive"
        "$bin" "$archive" "archive-$kind" "$root" "$assets" ${parent:+"$parent"}
        exit 0
    fi
    if [ "$kind" = data ] && [ -z "$generated" ]; then "$bin" "$parent" archive-control "$root" "$assets" >/dev/null; fi
    observers=${S1_RAW_OBSERVERS:-} own=observe inventory=$kind-inputs production=production
    if [ "$kind" = goals ]; then
        observers=${S1_GOAL_OBSERVERS:-} own=goal_changes inventory=goal-inputs production=goal-production
    fi
    # The sources must not change between the build and the report.
    measure() { "$bin" "$root" "$inventory" "$assets"; "$bin" "$root" "$production"; }
    measure >"$tmp/inputs"
    if [ -z "$observers" ]; then
        observers=$tmp/observers
        sh "$assets/$own/build.sh" "${MAKOTO_TOOLS:-$root/target/toolchain}/makoto-seed" "$observers" >&2
    fi
    case $observers in /*) ;; *) observers=$PWD/$observers;; esac
    if [ "$kind" = goals ]; then
        # Keep one copy of the scripts and plans throughout a long replay.
        schedule=$tmp/goals
        mkdir "$schedule"
        cp "$assets/"*.sh "$assets/generated.txt" "$assets/"goals.* "$schedule/"
        assets=$schedule
    fi
    mkdir "$work"
    case "$kind" in
        control|data) sh "$assets/observe.sh" "$kind" "$root" "$observers" "$bin" "$work";;
        full) sh "$assets/extended.sh" "$root" "$assets" "$observers" "$bin" "$work";;
        static) sh "$assets/validator.sh" "$root" "$assets" "$observers" "$bin" "$work";;
        goals) sh "$assets/generator.sh" "$root" "$assets" "$observers" "$bin" "$work";;
    esac
    sh "$assets/compare.sh" "$kind" "$work"
    [ -z "$generated" ] || exit 0
    mkdir "$work/lean"
    sh "$assets/replay.sh" "$kind" "$root" "$assets" "$work" "$jobs" "$checked"
    case "$kind" in
        data) [ -n "$checked" ] || "$bin" "$work" parent-proof "$parent";;
        full) sh "$assets/controls.sh" "$assets" "$bin" "$work";;
        static) sh "$assets/static_controls.sh" "$assets" "$bin" "$work";;
        goals) sh "$assets/goal_controls.sh" "$root" "$assets" "$bin" "$work";;
    esac
    case "$kind" in full|static|goals) sh "$assets/reject.sh" "$assets" "$bin" "$work" "$kind" "$jobs";; esac
    measure >"$tmp/after"
    cmp "$tmp/inputs" "$tmp/after"
    "$bin" "$work" "finish-$kind" "$root" "$assets" ${parent:+"$parent"}
    exit 0
fi
# The calls.
planner=$root/formal/lean/audit/S1/data_cases
schedule=$tmp/schedule
mkdir "$schedule"
cp "$assets/"*.sh "$assets/generated.txt" "$schedule/"
cp "$planner/replay/$family."* "$planner/plans.json" "$schedule/"
if [ -n "$archive" ]; then
    sh "$schedule/compare.sh" "$family" "$archive"
    "$bin" "$archive" archive-calls "$root" "$schedule" "$family"
    exit 0
fi
if [ -n "${S1_DATA_DRIVER:-}" ]; then
    case $S1_DATA_DRIVER in /*) driver=$S1_DATA_DRIVER;; *) driver=$PWD/$S1_DATA_DRIVER;; esac
else
    mkdir "$tmp/driver"
    sh "$planner/build.sh" "$tmp/driver"
    driver=$tmp/driver/target/debug/s1_data_cases
fi
"$driver" plan "$family" "$schedule/plans.json" >/dev/null
measure() { "$bin" "$root" call-inputs "$schedule" "$family"; "$bin" "$root" call-production; }
measure >"$tmp/inputs"
mkdir "$work"
sh "$schedule/call_generation.sh" "$family" "$root" "$schedule" "$bin" "$driver" "$work"
sh "$schedule/compare.sh" "$family" "$work"
[ -z "$generated" ] || exit 0
mkdir "$work/lean"
sh "$schedule/replay.sh" "$family" "$root" "$schedule" "$work" "$jobs" ""
sh "$schedule/call_controls.sh" "$family" "$schedule" "$bin" "$work"
sh "$schedule/reject.sh" "$schedule" "$bin" "$work" "$family" "$jobs" "$driver"
measure >"$tmp/after"
cmp "$tmp/inputs" "$tmp/after"
"$bin" "$work" finish-calls "$root" "$schedule" "$family"
