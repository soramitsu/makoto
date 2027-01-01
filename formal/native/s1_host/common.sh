#!/bin/sh
# Host process adapter for the checked S1 release and proof plans.
# Loaded by host_call_audit.sh. All module and package names passed
# to shell loops come from the checked plan or the import scheduler.
set -eu
set -f

build_driver() { sh "$here/service_build.sh" "$1" "$job"; }
host() { "$S1_HOST" "$@"; }
calls() { "$S1_CALLS" "$@"; }
plan_names() { host names "$job/plan" "$1"; }
absolute() { (CDPATH='' cd -- "$1" && pwd -P); }
lean_run() (
    cd "$tree"
    ulimit -s "$(ulimit -H -s)"
    export LEAN_PATH="$tree" LEAN_NUM_THREADS=1
    lean -j1 -s131072 -M6800 -DwarningAsError=true "$@" 2>&1
)
release_packet() {
    case "$1" in
        crypto|tls) archive=$provider/$1.zip;;
        *) archive=$reviewed/$1.zip;;
    esac
    "$S1_CONTRACTS" member "$archive" "$1.ofuda"
}
inventory() {
    mkdir "$2"
    for suffix in json ukehi json.lean-observation; do
        cp "$inputs/$1.$suffix" "$2/$suffix"
    done
    release_packet "$1" >"$2/ofuda"
    "$S1_GOALS" --inventory "$1" "$2/json" "$2/ukehi" "$2/json.lean-observation" "$2/ofuda" >"$2/result"
}
unchanged() {
    inventory "$1" "$job/after-$1"
    for suffix in json ukehi json.lean-observation ofuda result; do
        cmp "$job/before-$1/$suffix" "$job/after-$1/$suffix"
    done
}
# Check every available copy. The first source in search order must
# have an adjacent checked object, even when later caches also match.
link_parent() {
    file=$(printf '%s' "$1" | tr . /)
    shift
    object=''
    for cache in "$@"; do
        [ -d "$cache" ] || fail "missing cache for $file"
        if [ -f "$cache/$file.lean" ]; then
            cmp "$tree/$file.lean" "$cache/$file.lean"
            if [ -z "$object" ]; then object=$cache/$file.olean; fi
        fi
    done
    [ -f "$object" ] || fail "missing checked parent $file"
    ln -s "$object" "$tree/$file.olean"
}
# The scheduler verifies that no local imports are missing or cyclic.
# Only the requested modules are compiled. Every other import is pinned
# to source from a trusted proof tree before its object is used.
replay() {
    "$S1_PACKAGE" stage "$job/sources" "$tree" >"$job/all"
    : >"$job/selected"
    while IFS= read -r layer; do
        for module in $layer; do
            if [ -s "$job/cached" ] && grep -Fqx "$module" "$job/cached"; then
                link_parent "$module" "$service_cache" >&2
            elif grep -Fqx "$module" "$job/pending"; then
                echo "$module" >>"$job/selected"
                printf '%s ' "$module"
            else
                link_parent "$module" "$@" >&2
            fi
        done
        printf '\n'
    done <"$job/all" >"$job/layers"
    LC_ALL=C sort "$job/pending" >"$job/want"
    LC_ALL=C sort "$job/selected" >"$job/did"
    cmp "$job/want" "$job/did"
    if [ -f "$job/check.lean" ]; then
        sh "$package/replay.sh" "$tree" "$job" "$jobs"
        cat "$job/audit"
    else
        sh "$package/replay.sh" "$tree" "$job" "$jobs" --modules-only
    fi
}

closure() {
    sh "$package/sources.sh" --basis >"$job/basis"
    printf '%s' "$1" >"$job/closure-roots"
    calls sources-file "$job/closure-roots" "$job/basis" "$here" >"$job/sources"
    host wire "$job/sources" >"$job/wire"
}
check_core() { calls core "$task" "$1" "$2" >/dev/null; }
check_probe() {
    probe=$1
    shift
    output=$job/$probe.out
    lean_run --run "$here/$probe.lean" "$@" >"$output" || { tail -c 3500 "$output" >&2; exit 1; }
    calls probe "$task" "$probe" "$output" >/dev/null
    cat "$output"
}
bind_core() {
    cp "$inputs/$1.json" "$job/input"
    cp "$inputs/$1.ukehi" "$job/transcript"
    release_packet "$1" >"$job/ofuda"
    "$S1_GOALS" --release "$1" "$job/transcript" "$job/ofuda" >/dev/null
    host core "$job/transcript" "$job/input"
}
recheck_binding() {
    release_packet "$1" >"$job/after-packet"
    cmp "$job/ofuda" "$job/after-packet"
    cmp "$job/transcript" "$inputs/$1.ukehi"
    check_core "$job/input" "$inputs/$1.json"
}

join_workers() {
    failed=0
    for pid in $workers; do wait "$pid" || failed=1; done
    test "$failed" = 0
    workers='' running=0
}
