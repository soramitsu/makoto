#!/bin/sh
# The Echo and ownership probes can themselves be checked theorem roots.
# Snapshot all probes before replay, then run the staged files without
# replacing any source that Lean already checked.
set -eu
scheduler_inputs() {
    cmp "$row_syntax" "$here/EchoRowSyntax.lean"
    cmp "$before/release/json.lean-observation" "$1/release/json.lean-observation"
    cmp "$1/echo.json" "$contracts/echo/core.json"
    cmp "$1/echo.json" "$records/echo.json"
    case "$task" in
        echo-setup|echo-dispatch) cmp "$1/echo.json" "$worker_tree/echo.json";;
    esac
    case "$task" in
        echo-dispatch) cmp "$1/echo.json" "$setup/echo.json";;
        echo-worker-clock) cmp "$1/echo.json" "$dispatch/echo.json";;
        task-levels) cmp "$1/echo.json" "$clock/echo.json";;
    esac
}
scheduler_probes() {
    while IFS= read -r name; do
        staged=$tree/$name.lean
        if [ ! -f "$staged" ]; then cp "$job/$name.lean" "$staged"; fi
        cmp "$job/$name.lean" "$staged"
    done <"$job/probes"
    while IFS= read -r name; do
        lean_run --run "$tree/$name.lean" "$@" </dev/null >"$job/output" ||
            { tail -c 3500 "$job/output" >&2; exit 1; }
        calls probe "$task" "$name" "$job/output" >/dev/null
        cat "$job/output"
    done <"$job/probes"
    while IFS= read -r name; do
        cmp "$job/$name.lean" "$here/$name.lean"
        cmp "$job/$name.lean" "$tree/$name.lean"
    done <"$job/probes"
}
# This proof imports the clock tree but checks the graph of each Windows
# package. Bind every probe input to its own release and verify it again
# after the probe, including the provider releases for crypto and TLS.
level_receipts() {
    "$S1_CONTRACTS" "$1" transfer "$job/before-transfer/json" "$job/before-transfer/ofuda" \
        "$reviewed/transfer.zip" "$tree/levels/transfer"
}
scheduler_levels() {
    packages=$("$S1_COMPARISON" packages windows-release)
    mkdir "$tree/levels"
    set --
    for item in $packages; do
        inventory "$item" "$job/before-$item"
        cp "$job/before-$item/json" "$tree/levels/$item.json"
        cp "$job/before-$item/ukehi" "$tree/levels/$item.ukehi"
        if [ "$item" = transfer ]; then
            mkdir "$tree/levels/transfer"
            level_receipts stage >"$job/transfer-tag"
        fi
        set -- "$@" "$tree/levels/$item.json"
    done
    cmp "$tree/echo.json" "$tree/levels/echo.json"
    scheduler_probes "$@"
    for item in $packages; do
        cmp "$job/before-$item/json" "$tree/levels/$item.json"
        cmp "$job/before-$item/ukehi" "$tree/levels/$item.ukehi"
        unchanged "$item"
        if [ "$item" = transfer ]; then
            level_receipts verify >"$job/transfer-after"
            cmp "$job/transfer-tag" "$job/transfer-after"
        fi
    done
}
scheduler_replay() {
    host text "$job/plan" root >"$job/scheduler-roots"
    plan_names probes >"$job/probes"
    while IFS= read -r name; do cp "$here/$name.lean" "$job/$name.lean"; done <"$job/probes"
    plan_names modules >"$job/pending"
    calls sources-file "$job/scheduler-roots" "$job/known" "$here" >"$job/sources"
    calls audit "$task" >"$job/check.lean"
    replay "$@"
    if [ "$task" = task-levels ]; then
        scheduler_levels
    elif [ "$task" = task-owners ]; then
        scheduler_probes "$tree/post.json" "$tree/gate.json"
    else
        scheduler_probes "$tree/echo.json"
    fi
    host text "$job/plan" root >"$job/recheck-roots"
    cmp "$job/scheduler-roots" "$job/recheck-roots"
    calls sources-file "$job/recheck-roots" "$job/known" "$here" >"$job/rechecked"
    cmp "$job/sources" "$job/rechecked"
}
task_owners() {
    bind_core gate
    cmp "$calls_dir/gate.json" "$job/input"
    cp "$calls_dir/post.json" "$job/post"
    echo '{"core":"sha256:2d1b96a0a376af46524d98152a0c6e6a689d0f947cb66a84f870680d035ee5d8"}' >"$job/allocation"
    host core "$job/allocation" "$job/post"
    sh "$package/sources.sh" --basis >"$job/known"
    mkdir "$work"
    tree=$(absolute "$work")
    cp "$job/post" "$tree/post.json"
    cp "$job/input" "$tree/gate.json"
    scheduler_replay "$(absolute "$calls_dir")" "$(absolute "$shared")"
    for dir in "$tree" "$calls_dir"; do
        cmp "$dir/post.json" "$job/post"
        cmp "$dir/gate.json" "$job/input"
    done
    recheck_binding gate
}
scheduler_echo() {
    row_syntax=$job/EchoRowSyntax.lean
    cp "$here/EchoRowSyntax.lean" "$row_syntax"
    echo_release "$before"
    claims_plan echo-rows
    tree=$(absolute "$records")
    generate_rows
    case "$task" in
        echo-composition) set -- "$tree" "$(absolute "$contracts")" "$(absolute "$owners")";;
        echo-workers) set -- "$tree";;
        echo-setup) set -- "$tree" "$(absolute "$worker_tree")";;
        echo-dispatch) set -- "$(absolute "$setup")" "$tree" "$(absolute "$worker_tree")";;
        # The joined entry imports both the dispatch proof and composition records.
        echo-worker-clock) set -- "$(absolute "$dispatch")" "$tree";;
        # Reuse the package proofs with the declaration and scheduler table.
        task-levels) set -- "$(absolute "$clock")" "$tree" "$(absolute "$contracts")";;
        *) fail "unknown scheduler job $task";;
    esac
    mkdir "$work"
    tree=$(absolute "$work")
    cp "$before/echo.json" "$tree/echo.json"
    scheduler_replay "$@"
    cmp "$before/echo.json" "$tree/echo.json"
}
