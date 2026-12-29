#!/bin/sh
# Exercise the replay boundaries without requiring Windows archives.
set -eu
pkg=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
. "$pkg/scheduler.sh"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cd "$tmp"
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
echo 'Checked scheduler Core, observation, row syntax and probe mutation refusals.'
