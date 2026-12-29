#!/bin/sh
# Replay the release-specific plans and compare each Lean probe transcript.
set -eu
run_service_probe() (
    label=$1
    if [ "$task" = host-static ]; then
        names=$(calls inputs "$task" "$label")
    else
        names=$packages
    fi
    set --
    for key in $names; do set -- "$@" "$tree/$key.json"; done
    out=$job/$label.out
    lean_run --run "$here/$label.lean" "$@" >"$out" || { tail -c 3500 "$out" >&2; exit 1; }
    if [ "$task" = host-static ]; then
        calls probe "$task" "$label" "$bodies" "$out" >/dev/null
    else
        calls probe "$task" "$label" "$out" >/dev/null
    fi
)
service_probes() {
    bodies=0
    for key in $packages; do
        cp "$job/before-$key/json" "$tree/$key.json"
        count=$(host value "$job/before-$key/result" bodies)
        bodies=$((bodies+count))
    done
    workers='' running=0
    while IFS= read -r label; do
        run_service_probe "$label" </dev/null &
        workers="$workers $!"
        running=$((running+1))
        if [ "$running" -ge "$jobs" ]; then join_workers; fi
    done <"$job/probes"
    join_workers
    while IFS= read -r label; do cat "$job/$label.out"; done <"$job/probes"
    for key in $packages; do
        check_core "$job/before-$key/json" "$tree/$key.json"
        unchanged "$key"
    done
}
root=$(host text "$job/plan" root)
plan_names probes >"$job/probes"
plan_names modules >"$job/pending"
calls audit "$task" >"$job/check.lean"
if [ "$kind" = wake ]; then
    bind_core echo
    closure "$root"
    mkdir "$work" "$work/proof"
    tree=$(absolute "$work/proof")
    replay "$(absolute "$pending")"
    path=$(absolute "$inputs")/echo.json
    while IFS= read -r probe; do check_probe "$probe" "$path" </dev/null; done <"$job/probes"
    recheck_binding echo
else
    packages=$(host text "$job/plan" package)
    for key in $packages; do inventory "$key" "$job/before-$key"; done
    closure "$root HostReadyInputs"
    calls parents "$task" "$job/wire" >"$job/parents"
    mkdir "$work"
    tree=$(absolute "$work")
    if [ "$kind" = service ]; then
        plan_names checked >>"$job/pending"
        replay "$(absolute "$questions/lean")"
        service_probes
    else
        if [ "$task" = gate ]; then
            path=$tree/gate.json
            cp "$job/before-gate/json" "$path"
            replay "$(absolute "$finite")" "$(absolute "$calls_dir")"
        else
            path=$(absolute "$static")/$packages.json
            check_core "$job/before-$packages/json" "$path"
            replay "$(absolute "${parent:-$static}")"
        fi
        while IFS= read -r probe; do
            if [ "$probe" = TaskSelectionProbe ]; then
                check_probe "$probe" </dev/null
            else
                check_probe "$probe" "$path" </dev/null
            fi
        done <"$job/probes"
        unchanged "$packages"
        check_core "$job/before-$packages/json" "$path"
    fi
fi
