#!/bin/sh
# Coordinate the observers and the Lean processes. The Makoto reader checks
# the source inventories, decodes the events and reconstructs the reports.
set -eu
kind=$1
shift
assets=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
# The observers and generators of all kinds are built from toolchain/. The
# calls can also replay a former source tree.
case "$kind" in
    control|data|full|static|goals) snapshots=no;;
    calls) snapshots=yes;;
    *) echo "Unknown replay $kind" >&2; exit 1;;
esac
root=$(CDPATH='' cd -- "$assets/../../.." && pwd)
usage() {
    suffix='[--jobs 1|2]'
    if [ "$kind" = data ]; then suffix="$suffix [--parent DIR] [--checked TRUSTED]"; fi
    if [ "$snapshots" = yes ]; then suffix="[--sources ROOT] $suffix [--snapshot]"; fi
    if [ "$kind" = calls ]; then suffix="$suffix [--family values|loans|slices|vectors]"; fi
    echo "Usage: $kind (--work NEW | --archive DIR) $suffix"
}
fail() { echo "$*" >&2; exit 1; }
snapshot=no
family=values
archive="" work="" source="" checked="" parent="" jobs=1
while [ "$#" -gt 0 ]; do
    case "$1" in
        --help|-h) usage; exit 0;;
        --snapshot)
            [ "$snapshots" = yes ] && [ "$snapshot" = no ] || fail 'unexpected --snapshot'
            snapshot=yes
            shift
            continue;;
    esac
    [ "$#" -ge 2 ] && [ -n "$2" ] || fail "missing value for $1"
    case "$2" in /*) value=$2;; *) value=$PWD/$2;; esac
    case "$1" in
        --archive) [ -z "$archive" ] || fail 'duplicate archive'; archive=$value;;
        --work) [ -z "$work" ] || fail 'duplicate work'; work=$value;;
        --sources) [ "$snapshots" = yes ] || fail 'unexpected --sources'; source=$value;;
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
    [ -z "$work$checked" ] || fail 'expected archive alone'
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
if [ "$snapshots" = no ]; then
    if [ "$kind" = data ] && [ -z "$parent" ]; then parent=$(dirname "${archive:-$work}")/core; fi
    if [ -n "$archive" ]; then
        "$bin" "$archive" "archive-$kind" "$root" "$assets" ${parent:+"$parent"}
        exit 0
    fi
    if [ "$kind" = data ]; then "$bin" "$parent" archive-control "$root" "$assets" >/dev/null; fi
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
        cp "$assets/"*.sh "$assets/"goals.* "$schedule/"
        assets=$schedule
    fi
    mkdir "$work" "$work/lean"
    case "$kind" in
        control|data) sh "$assets/observe.sh" "$kind" "$root" "$observers" "$bin" "$work";;
        full) sh "$assets/extended.sh" "$root" "$assets" "$observers" "$bin" "$work";;
        static) sh "$assets/validator.sh" "$root" "$assets" "$observers" "$bin" "$work";;
        goals) sh "$assets/generator.sh" "$root" "$assets" "$observers" "$bin" "$work";;
    esac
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
# The calls. A former source tree has a report with an inventory of the Rust
# generators that wrote its programs. --sources names the tree of a published
# archive, --snapshot takes the one of revision 99ee3e40. A new replay of such
# a tree checks its proofs on the programs of this checkout, which must be the
# same byte for byte.
planner=$root/formal/lean/audit/S1/data_cases
schedule=$tmp/schedule
mkdir "$schedule"
cp "$assets/"*.sh "$schedule/"
cp "$planner/replay/$family."* "$schedule/"
form=calls inventory=call-inputs
if [ "$snapshot" = yes ]; then
    form=calls-snapshot inventory=call-inputs-former
    cp "$planner/replay/99ee3e40/"* "$schedule/"
    git -C "$root" show 64e4720f601cfe9b1cdb5d10cfa16793a8ed0f7b9fe89b3fdd8d13af2c5cb56a:formal/lean/audit/S1/data_cases/plans.json >"$schedule/plans.json"
    if [ -z "$source" ]; then
        source=$tmp/snapshot
        mkdir "$source"
        git -C "$root" archive 99ee3e4011753c9c89be2e2b1ac75f574df5416b24a358bf506710cc488f6b7a \
            Cargo.toml Cargo.lock crates std formal/lean/Makoto formal/lean/audit/S1 \
            formal/lean/audit/NativeProof/CoreJson.lean formal/native/windows/CoreBytes.lean >"$tmp/source.tar"
        tar -xf "$tmp/source.tar" -C "$source"
    fi
elif [ -n "$source" ]; then
    form=calls-former inventory=call-inputs-former
    git -C "$root" cat-file blob bee03ae1da16fed3b7df947043ecaa8adc92e6ba06ffcdf65aa7a342b6985c93 >"$schedule/plans.json"
else
    source=$root
    cp "$planner/plans.json" "$schedule/"
fi
# The edits of the Makoto validator. The plan of a former tree has those of
# the Rust validator.
cp "$planner/plans.json" "$schedule/changes.json"
if [ -n "$archive" ]; then
    "$bin" "$archive" "archive-$form" "$source" "$schedule" "$family"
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
measure() { "$bin" "$source" "$inventory" "$schedule" "$family"; "$bin" "$root" call-production; }
measure >"$tmp/inputs"
mkdir "$work" "$work/lean"
sh "$schedule/call_generation.sh" "$family" "$root" "$schedule" "$bin" "$driver" "$work"
sh "$schedule/replay.sh" "$family" "$source" "$schedule" "$work" "$jobs" ""
sh "$schedule/call_controls.sh" "$family" "$schedule" "$bin" "$work"
sh "$schedule/reject.sh" "$schedule" "$bin" "$work" "$family" "$jobs" "$driver"
measure >"$tmp/after"
cmp "$tmp/inputs" "$tmp/after"
"$bin" "$work" "finish-$form" "$source" "$schedule" "$family"
