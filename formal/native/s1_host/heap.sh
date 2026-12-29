#!/bin/sh
# Heap and reserve proofs share the same partition of checked prerequisites
# and fresh proof modules. The allocation plan fixes each probe's arguments.
set -eu
prepare_modules() {
    plan_names modules >"$job/modules"
    roots=$(tr '\n' ' ' <"$job/modules")
    closure "$roots"
    mode=replay
    if [ "$kind" = reserve ] && [ -n "$finite" ]; then mode=finite; fi
    calls "$mode" "$task" "$job/wire" >"$job/stage"
    host names "$job/stage" pending >"$job/pending"
    host text "$job/stage" audit >"$job/check.lean"
    host probes "$job/plan" "$job/stage" >"$job/probes"
}
heap_samples() {
    set --
    while read -r probe key; do
        if [ -n "$key" ]; then
            case " $* " in *" $key "*) ;; *) set -- "$@" "$key";; esac
        fi
    done <"$job/probes"
    sh "$here/service.sh" samples --work "$tree/samples" --compiler "$compiler" --names "$@"
    for key in "$@"; do cp "$tree/samples/$key.json" "$job/$key.json"; done
}
heap_probes() {
    if [ "$task" = task-source ]; then
        folder=$tree
        cp "$job/post.json" "$tree/post.json"
        cp "$job/input" "$job/gate.json"
        cp "$job/gate.json" "$tree/gate.json"
    else
        folder=$tree/samples
        heap_samples
    fi
    while read -r probe key; do
        if [ -n "$key" ]; then
            path=$folder/$key.json
            check_probe "$probe" "$path" </dev/null
            check_core "$job/$key.json" "$path"
        else
            check_probe "$probe" </dev/null
        fi
    done <"$job/probes"
    if [ "$task" = task-source ]; then
        check_core "$job/post.json" "$proof/samples/contractbox.json"
        recheck_binding gate
    fi
}
if [ "$kind" = reserve ]; then
    name=$(host text "$job/plan" package)
    inventory "$name" "$job/before-$name"
elif [ "$task" = task-source ]; then
    cp "$proof/samples/contractbox.json" "$job/post.json"
    bind_core gate
fi
mkdir "$work"
tree=$(absolute "$work")
if [ "$kind" = reserve ]; then cp "$job/before-$name/json" "$tree/program.json"; fi
prepare_modules
if [ -n "$finite" ]; then
    replay "$(absolute "$proof")" "$(absolute "$finite")"
else
    replay "$(absolute "$proof")"
fi
if [ "$kind" = reserve ]; then
    calls allocator "$task" >"$job/allocator"
    lean_run --stdin <"$job/allocator" >"$job/result" || { tail -c 3500 "$job/result" >&2; exit 1; }
    calls probe "$task" stdin "$job/result" >/dev/null
    unchanged "$name"
    check_core "$job/before-$name/json" "$tree/program.json"
    cat "$job/result"
else
    heap_probes
fi
