# Shared orchestration for branch_execution.sh and loop_execution.sh.
# Keep the reference interpreter separate from the checks of its observations.
source "$here/scalar_sources/replay.sh"
source "$here/production/tools.sh"

setup_execution() {
    local -a args
    local driver=
    execution_kind=$1
    qualified=
    shift
    args=()
    while [[ $# -gt 0 ]]; do
        case "$1" in
            --makotoc) driver=$2; shift 2 ;;
            --qualified)
                if [[ $execution_kind != branch ]]; then return 2; fi
                qualified=$(CDPATH='' cd "$2" && pwd -P)
                shift 2 ;;
            -h|--help)
                echo "Usage: $0 [--kamotsu FILE] [--makotoc FILE] [--harness FILE] [--lean-bin DIR] [--lean-path DIR]"
                if [[ $execution_kind == branch ]]; then echo '    --qualified DIR  Reuse a guarded receipt fixture'; fi
                exit 0 ;;
            *) args+=("$1"); shift ;;
        esac
    done
    setup_receipts ${args[@]+"${args[@]}"}
    if [[ -n $driver ]]; then MAKOTOC=$driver; fi
    production_makotoc
    # The front end of toolchain/front is one program and takes --std. An
    # installed makotoc has neither property.
    if [[ -d $(dirname "$MAKOTOC")/../libexec/makoto ]]; then
        echo "$MAKOTOC is an installed compiler, --makotoc takes the program of toolchain/front/check.sh" >&2
        return 2
    fi
    cp "$MAKOTOC" "$work/makotoc"
    if [[ -z ${EXECUTION:-} ]]; then
        build_kernel_tool execution
        EXECUTION=$work/execution/target/debug/execution
    fi
    if [[ $execution_kind == loop ]]; then
        if [[ -z ${RECEIPT_IDENTITY:-} ]]; then
            build_kernel_tool receipt_identity
            RECEIPT_IDENTITY=$work/receipt_identity/target/debug/receipt_identity
        fi
    fi
}

# The statement, loop and contract rules that the proofs assume are pinned in
# host_call/reviewed.txt. host_call/test.sh has their controls.
check_interpreter() {
    . "$here/host_call/tools.sh"
    host_call_program
    host_reviewed
    if [[ $1 == Executed ]]; then KAMOTSU=$KAMOTSU bash "$here/lowering.sh" loop_goals; fi
}

release_core() {
    local original=$1 pkg=$2 archive=$3 dir=$4
    env -i PATH=/usr/bin:/bin:/usr/sbin:/sbin HOME="$work" "$work/makotoc" emit-core --std "$root/std" "$pkg" > "$dir/emitted"
    "$EXECUTION" release "$original" "$dir/emitted" "$archive" > "$dir/$original.json"
    production_observer execution EXECUTION_OBSERVER
}

prove_execution() (
    local dir=$1 original=$2 name=$3 inventory=$4 template=$5 goal=$6 observed
    cd "$dir"
    if [[ $name != "$original" ]]; then
        "$EXECUTION" mutate "$name" "$original.json" > "$name.json"
    fi
    if [[ $execution_kind == branch ]]; then observed=compare; else observed=countdown; fi
    "$EXECUTION_OBSERVER" "$observed" "$name.json" > "$name.events"
    "$EXECUTION" events "$name" "$name.events" "$goal"
    "$EXECUTION" "$execution_kind" "$name" "$name.json" "$inventory" "$template" "$goal" > "$name.lean"
    export PATH=$lean_bin:$PATH LEAN_PATH=$dir:$modules:$formal/.lake/build/lib/lean
    if [[ $name == "$original" ]]; then
        "$lean_bin/lean" -j2 -DwarningAsError=true -o "$name.olean" "$name.lean"
        "$lean_bin/leanchecker" "$name"
    else
        if "$lean_bin/lean" -j2 -DwarningAsError=true "$name.lean" > "$name.log" 2>&1; then
            echo "Changed $name unexpectedly passed the correspondence proof" >&2
            exit 1
        fi
        grep -Fq 'error:' "$name.log" || { cat "$name.log" >&2; exit 1; }
    fi
)
