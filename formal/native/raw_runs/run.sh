#!/bin/sh
# Coordinate the independent Cargo and Lean processes. Makoto checks the
# source inventories, decodes the events and reconstructs the reports.
set -eu
kind=$1
shift
assets=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
case "$kind" in
    full|static|goals|calls) extended=yes;;
    control|data) extended=no;;
    *) echo "Unknown replay $kind" >&2; exit 1;;
esac
root=$(CDPATH='' cd -- "$assets/../../.." && pwd)
usage() {
    suffix='[--interpreter FILE]'
    if [ "$kind" = data ]; then suffix='[--parent DIR] [--checked TRUSTED]'; fi
    if [ "$extended" = yes ]; then suffix='[--snapshot]'; fi
    if [ "$kind" = calls ]; then suffix="$suffix [--family values|loans|slices|vectors]"; fi
    echo "Usage: $kind (--work NEW | --archive DIR) [--sources ROOT] [--jobs 1|2] $suffix"
}
fail() { echo "$*" >&2; exit 1; }
snapshot=no
family=values
archive="" work="" source="" interpreter="" checked="" parent="" jobs=1
while [ "$#" -gt 0 ]; do
    case "$1" in
        --help|-h) usage; exit 0;;
        --snapshot)
            [ "$extended" = yes ] && [ "$snapshot" = no ] || fail 'unexpected --snapshot'
            snapshot=yes
            shift
            continue;;
    esac
    [ "$#" -ge 2 ] && [ -n "$2" ] || fail "missing value for $1"
    case "$2" in /*) value=$2;; *) value=$PWD/$2;; esac
    case "$1" in
        --archive) [ -z "$archive" ] || fail 'duplicate archive'; archive=$value;;
        --work) [ -z "$work" ] || fail 'duplicate work'; work=$value;;
        --sources) source=$value;;
        --jobs) jobs=$2;;
        --family)
            [ "$kind" = calls ] || fail 'unexpected --family'
            case "$2" in values|loans|slices|vectors) family=$2;; *) fail 'unknown family';; esac;;
        --interpreter) [ "$kind" = control ] || fail 'expected --parent'; interpreter=$value;;
        --parent) [ "$kind" = data ] || fail 'expected --interpreter'; parent=$value;;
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
if [ "$extended" = yes ]; then
    mode=$kind
    if [ "$snapshot" = yes ]; then
        if [ "$kind" = full ]; then mode=snapshot; else mode=$kind-snapshot; fi
        if [ -z "$source" ]; then
            source=$tmp/snapshot
            mkdir "$source"
            revision=7013f4fc50477bf059a8e1580c290368852d004ecd16e5a690200cc5077a3b05
            if [ "$kind" = calls ]; then revision=99ee3e4011753c9c89be2e2b1ac75f574df5416b24a358bf506710cc488f6b7a; fi
            git -C "$root" archive "$revision" \
                Cargo.toml Cargo.lock crates std formal/lean/Makoto formal/lean/audit/S1 \
                formal/lean/audit/NativeProof/CoreJson.lean formal/native/windows/CoreBytes.lean >"$tmp/source.tar"
            tar -xf "$tmp/source.tar" -C "$source"
        fi
    elif [ -z "$source" ]; then
        source=$root
    fi
    if [ "$kind" = goals ]; then
        # Keep one copy of the shell scripts and theorem plans throughout a
        # long replay. The ghost-binding extension adds two proof controls.
        schedule=$tmp/goals
        mkdir "$schedule"
        cp "$assets/"*.sh "$assets/"goals.* "$schedule/"
        if [ "$snapshot" = no ] && grep -q '^import DataGhostBind$' \
                "$source/formal/lean/audit/S1/DataGoalGen.lean"; then
            cp "$assets/current/"goals.* "$schedule/"
        fi
        assets=$schedule
    fi
    if [ "$kind" = calls ]; then
        planner=$root/formal/lean/audit/S1/data_cases
        schedule=$tmp/schedule
        mkdir "$schedule"
        cp "$assets/"*.sh "$schedule/"
        cp "$planner/replay/$family."* "$schedule/"
        if [ "$snapshot" = yes ]; then
            cp "$planner/replay/99ee3e40/"* "$schedule/"
            git -C "$root" show 64e4720f601cfe9b1cdb5d10cfa16793a8ed0f7b9fe89b3fdd8d13af2c5cb56a:formal/lean/audit/S1/data_cases/plans.json >"$schedule/plans.json"
        else
            cp "$planner/plans.json" "$schedule/"
        fi
        if [ -n "$archive" ]; then
            "$bin" "$archive" "archive-$mode" "$source" "$schedule" "$family"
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
        "$bin" "$source" call-inputs "$schedule" "$family" >"$tmp/inputs"
        mkdir "$work"
        mkdir "$work/lean"
        assets=$schedule
        sh "$assets/call_generation.sh" "$family" "$source" "$schedule" "$bin" "$driver" "$work"
        sh "$assets/replay.sh" "$family" "$source" "$schedule" "$work" "$jobs" ""
        sh "$assets/call_controls.sh" "$family" "$schedule" "$bin" "$work"
        sh "$assets/reject.sh" "$schedule" "$bin" "$work" "$family" "$jobs" "$driver"
        "$bin" "$source" call-inputs "$schedule" "$family" >"$tmp/after"
        cmp "$tmp/inputs" "$tmp/after"
        "$bin" "$work" "finish-$mode" "$source" "$schedule" "$family"
        exit 0
    fi
    if [ -n "$archive" ]; then
        "$bin" "$archive" "archive-$mode" "$source" "$assets"
        exit 0
    fi
    case "$kind" in
        full) inputs=full-inputs driver=extended;;
        static) inputs=static-inputs driver=validator;;
        goals) inputs=goal-inputs driver=generator;;
    esac
    "$bin" "$source" "$inputs" "$assets" >"$tmp/inputs"
    mkdir "$work"
    mkdir "$work/lean"
    sh "$assets/$driver.sh" "$source" "$assets" "$bin" "$work"
    sh "$assets/replay.sh" "$kind" "$source" "$assets" "$work" "$jobs" ""
    case "$kind" in
        full) sh "$assets/controls.sh" "$assets" "$bin" "$work";;
        static) sh "$assets/static_controls.sh" "$assets" "$bin" "$work";;
        goals) sh "$assets/goal_controls.sh" "$source" "$assets" "$bin" "$work";;
    esac
    sh "$assets/reject.sh" "$assets" "$bin" "$work" "$kind" "$jobs"
    "$bin" "$source" "$inputs" "$assets" >"$tmp/after"
    cmp "$tmp/inputs" "$tmp/after"
    "$bin" "$work" "finish-$mode" "$source" "$assets"
    exit 0
fi
if [ -z "$source" ]; then
    source=$tmp/prior
    mkdir "$source"
    git -C "$root" archive 75826d8bebaf4d58fb26e4975809433e58be82864cdcf63fac33b1cf3953cb5f \
        Cargo.toml Cargo.lock crates std formal/lean/audit/S1 \
        formal/lean/audit/NativeProof/CoreJson.lean formal/native/windows/CoreBytes.lean >"$tmp/source.tar"
    tar -xf "$tmp/source.tar" -C "$source"
fi
if [ "$kind" = control ]; then
    suffix=
    if [ -z "$interpreter" ]; then
        if [ -n "$archive" ]; then interpreter=$archive/exec.rs
        else interpreter=$source/crates/makoto-interp/src/exec.rs; fi
    fi
    parent=$interpreter
else
    suffix=-data
    if [ -z "$parent" ]; then parent=$(dirname "${archive:-$work}")/core; fi
    interpreter=$parent/exec.rs
fi
if [ -n "$archive" ]; then
    "$bin" "$archive" "archive$suffix" "$source" "$assets" "$parent"
    exit 0
fi
if [ "$kind" = control ]; then
    "$bin" "$source" inputs "$assets" "$interpreter" >/dev/null
    echo 'Using the pinned pre-repair interpreter source.'
else
    "$bin" "$parent" archive "$source" "$assets" "$interpreter" >/dev/null
    "$bin" "$source" data-inputs "$assets" >/dev/null
fi
mkdir "$work"
mkdir "$work/lean"
if [ "$kind" = control ]; then
    cp "$interpreter" "$work/exec.rs"
    interpreter=$work/exec.rs
    parent=$interpreter
fi
sh "$assets/observe.sh" "$kind" "$source" "$bin" "$work" "$interpreter"
sh "$assets/replay.sh" "$kind" "$source" "$assets" "$work" "$jobs" "$checked"
if [ "$kind" = data ] && [ -z "$checked" ]; then
    "$bin" "$work" parent-proof "$parent"
fi
"$bin" "$work" "finish$suffix" "$source" "$assets" "$parent"
