#!/bin/sh
# Exercise the replay boundaries without requiring Windows archives.
set -eu
pkg=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
. "$pkg/scheduler.sh"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
# Compare physical paths, as scheduler_echo does when loading its parents.
cd -P "$tmp"
job=$PWD/job tree=$PWD/tree here=$PWD/source
before=$job/before after=$job/after row_syntax=$job/EchoRowSyntax.lean
records=$PWD/records contracts=$PWD/contracts worker_tree=$PWD/workers setup=$PWD/setup
dispatch=$PWD/dispatch
mkdir -p "$tree" "$here" "$before/release" "$after/release" "$contracts/echo"
echo 'original' >"$row_syntax"
cp "$row_syntax" "$here/EchoRowSyntax.lean"
echo '{"modeled":true}' >"$before/release/json.lean-observation"
cp "$before/release/json.lean-observation" "$after/release/"
for dir in "$records" "$worker_tree" "$setup" "$dispatch"; do mkdir "$dir"; done
for dir in "$records" "$worker_tree" "$setup" "$dispatch" "$after"; do echo core >"$dir/echo.json"; done
echo core >"$contracts/echo/core.json"

reject() {
    set +e
    ( set -e; "$@" ) >out 2>err
    status=$?
    set -e
    test "$status" = 1 || { echo "unexpected status $status from $*" >&2; exit 1; }
}
task=echo-dispatch
scheduler_inputs "$after"
for file in "$here/EchoRowSyntax.lean" "$after/release/json.lean-observation" "$records/echo.json" \
    "$contracts/echo/core.json" "$worker_tree/echo.json" "$setup/echo.json" "$dispatch/echo.json"; do
    if [ "$file" = "$dispatch/echo.json" ]; then task=echo-worker-clock; fi
    cp "$file" saved
    echo changed >"$file"
    reject scheduler_inputs "$after"
    cp saved "$file"
    scheduler_inputs "$after"
done

# Changing a repeated root can leave the resolved sources identical.
# Check both the ordered root list and the resolved bytes after probes.
(
    task=echo-dispatch
    job=$PWD/imports
    mkdir "$job"
    : >"$job/known"
    host() {
        test "$1" = text
        test "$3" = root
        cat "$2"
    }
    plan_names() { :; }
    calls() {
        case "$1" in
            sources-file)
                test "$#" = 4
                test -s "$2"
                test "$3" = "$job/known"
                cat "$4/Local.lean" ;;
            audit) echo checked ;;
            *) return 1 ;;
        esac
    }
    replay() {
        cmp "$job/plan" "$job/scheduler-roots"
        cmp "$job/sources" "$here/Local.lean"
    }
    scheduler_probes() {
        case "$edit" in
            plan) echo Local >>"$job/plan" ;;
            roots) echo Local >>"$job/scheduler-roots" ;;
            source) echo changed >>"$here/Local.lean" ;;
        esac
    }
    for edit in unchanged plan roots source; do
        awk 'BEGIN {for (i=0;i<1024;i++) print "Local"}' >"$job/plan"
        echo original >"$here/Local.lean"
        if [ "$edit" = unchanged ]; then
            scheduler_replay
            cmp "$job/plan" "$job/recheck-roots"
            cmp "$job/sources" "$job/rechecked"
        else
            reject scheduler_replay
        fi
    done
)

# A clock proof may need a composition import absent from dispatch.
# Both trees must agree on any source they share.
(
    . "$pkg/common.sh"
    task=echo-worker-clock
    work=$PWD/clock
    echo_release() { cp "$after/echo.json" "$before/echo.json"; }
    claims_plan() { test "$1" = echo-rows; }
    generate_rows() { test "$tree" = "$records"; }
    scheduler_replay() {
        test "$#" = 2
        test "$1" = "$dispatch"
        test "$2" = "$records"
        for module in DispatchOnly RecordsOnly; do
            echo "$module" >"$tree/$module.lean"
            link_parent "$module" "$@"
            test -f "$tree/$module.olean"
        done
        echo original >"$tree/Shared.lean"
        cp "$tree/Shared.lean" "$dispatch/Shared.lean"
        touch "$dispatch/Shared.olean"
        echo changed >"$records/Shared.lean"
        reject link_parent Shared "$@"
        test ! -L "$tree/Shared.olean"
    }
    echo DispatchOnly >"$dispatch/DispatchOnly.lean"
    echo RecordsOnly >"$records/RecordsOnly.lean"
    touch "$dispatch/DispatchOnly.olean" "$records/RecordsOnly.olean"
    scheduler_echo
)

# Model a successful Lean process even when a source is edited during a
# later probe. A changed checked root must never be silently overwritten.
lean_run() {
    test "$1" = --run
    test "$2" = "$tree/$name.lean"
    cmp "$2" "$job/$name.lean"
    if [ "$name" = Probe ] && [ -n "$edit" ]; then echo changed >"$edit"; fi
    echo passed
}
calls() {
    test "$1" = probe
    test "$3" = "$name"
    test "$(cat "$4")" = passed
}
printf 'Root\nProbe\n' >"$job/probes"
for module in Root Probe; do
    echo "$module" >"$job/$module.lean"
    cp "$job/$module.lean" "$here/"
done
cp "$job/Root.lean" "$tree/"
edit=''
scheduler_probes echo.json >/dev/null
cmp "$tree/Probe.lean" "$job/Probe.lean"
echo different >"$tree/Root.lean"
reject scheduler_probes echo.json
test "$(cat "$tree/Root.lean")" = different
cp "$job/Root.lean" "$tree/"
for edit in "$here/Probe.lean" "$tree/Root.lean"; do
    reject scheduler_probes echo.json
    cp "$job/${edit##*/}" "$edit"
done
task=task-owners
edit=$tree/Probe.lean
reject scheduler_probes post.json gate.json
# Exercise the extra inputs of the task-level check. A correct probe
# output cannot conceal a changed release, snapshot or clock parent.
(
    task=task-levels
    clock=$PWD/clock
    S1_COMPARISON=level_packages
    S1_CONTRACTS=check_transfer
    reviewed=$PWD
    check_transfer() {
        test "$2" = transfer
        test "$3" = "$job/before-transfer/json"
        test "$4" = "$job/before-transfer/ofuda"
        test "$5" = "$reviewed/transfer.zip"
        test "$6" = "$tree/levels/transfer"
        case "$1" in
            stage) cp "$3" "$6/core.json"; echo row >"$6/receipt";;
            verify)
                cmp "$3" "$6/core.json"
                test "$(cat "$6/receipt")" = row
                if [ "$test_case" = tag ]; then echo changed; fi;;
            *) exit 2;;
        esac
        echo accepted
    }
    mkdir -p "$clock"
    echo core >"$clock/echo.json"
    scheduler_inputs "$after"
    echo different >"$clock/echo.json"
    reject scheduler_inputs "$after"
    level_packages() {
        test "$1" = packages && test "$2" = windows-release
        printf '%s\n' echo crypto tls transfer
    }
    inventory() {
        mkdir "$2"
        cp "$source/$1" "$2/json"
        cp "$source/$1.ukehi" "$2/ukehi"
    }
    unchanged() {
        cmp "$source/$1" "$job/before-$1/json"
        cmp "$source/$1.ukehi" "$job/before-$1/ukehi"
    }
    scheduler_probes() {
        test "$#" = 4
        test "$1" = "$tree/levels/echo.json"
        test "$2" = "$tree/levels/crypto.json"
        test "$3" = "$tree/levels/tls.json"
        test "$4" = "$tree/levels/transfer.json"
        cmp "$4" "$tree/levels/transfer/core.json"
        for name in $packages; do
            cmp "$source/$name.ukehi" "$tree/levels/$name.ukehi"
        done
        if [ -n "$edit" ]; then echo changed >"$edit"; fi
    }
    source=$PWD/core
    mkdir "$source"
    for item in echo crypto tls transfer; do
        echo core >"$source/$item"
        echo "$item questions" >"$source/$item.ukehi"
    done
    for test_case in good snapshot release echo receipt tag questions original; do
        tree=$PWD/$test_case
        job=$tree/job
        mkdir -p "$job"
        echo core >"$tree/echo.json"
        case "$test_case" in
            good) edit=''; scheduler_levels; continue;;
            receipt) edit=$tree/levels/transfer/receipt;;
            tag) edit='';;
            questions) edit=$tree/levels/crypto.ukehi;;
            original) edit=$source/transfer.ukehi;;
            snapshot) edit=$tree/levels/crypto.json;;
            release) edit=$source/tls;;
            echo) echo different >"$tree/echo.json"; edit='';;
        esac
        reject scheduler_levels
    done
)
echo 'Checked scheduler Core, observation, row syntax, level inputs and probe mutation refusals.'
