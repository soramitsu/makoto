# Shared orchestration for branch_execution.sh and loop_execution.sh.
# Keep the Rust reference interpreter separate from the Makoto checks.
source "$here/scalar_sources/replay.sh"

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
    if [[ -z $driver ]]; then driver=$(cargo_binary bin build --release --locked --offline -p makotoc --bin makotoc); fi
    cp "$driver" "$work/makotoc"
    if [[ -z ${EXECUTION:-} ]]; then
        build_kernel_tool execution
        EXECUTION=$work/execution/target/debug/execution
    fi
    if [[ -z ${RUNTIME_RVALUES:-} ]]; then
        build_kernel_tool runtime_rvalues
        RUNTIME_RVALUES=$work/runtime_rvalues/target/debug/runtime_rvalues
    fi
    if [[ $execution_kind == loop ]]; then
        if [[ -z ${RECEIPT_IDENTITY:-} ]]; then
            build_kernel_tool receipt_identity
            RECEIPT_IDENTITY=$work/receipt_identity/target/debug/receipt_identity
        fi
        if [[ -z ${RUNTIME_FRAMES:-} ]]; then
            build_kernel_tool runtime_frames
            RUNTIME_FRAMES=$work/runtime_frames/target/debug/runtime_frames
        fi
    fi
}

check_interpreter() {
    local runtime=$root/crates/makoto-interp/src
    "$RUNTIME_RVALUES" slots "$runtime/value.rs" "$runtime/exec.rs" "$here"
    if [[ $1 == Executed ]]; then
        KAMOTSU=$KAMOTSU bash "$here/lowering.sh" loop_goals
        "$RUNTIME_FRAMES" fold "$here/runtime_frames/guards.rs.in" "$runtime/exec/fold.rs"
    fi
    "$EXECUTION" rules "$1" "$here/execution/Rules.json" "$runtime"/{exec,value,spec_eval}.rs \
        "$here/runtime_arithmetic"/{big_binary,big_shift}.rs.in
}

# Resolve the precise dependency files reported by this Cargo build.
build_interpreter() (
    local name lib deps=
    local -a libraries
    libraries=()
    cd "$root"
    cargo build --locked --offline -p makoto-interp --message-format=json-render-diagnostics > "$work/libraries.json"
    for name in makoto_core makoto_interp serde_json; do
        lib=$(jq -ser --arg name "$name" '
            [.[] | select(.reason == "compiler-artifact" and .target.name == $name) |
              .filenames[] | select(endswith(".rlib"))] |
              if length == 1 then .[0] else error("missing interpreter dependency") end' "$work/libraries.json")
        libraries+=(--extern "$name=$lib")
        deps=$(dirname "$lib")
    done
    rustc --edition=2021 "$here/${execution_kind}_execution.rs" -o "$work/execute" \
        -L "dependency=$deps" "${libraries[@]}"
)

release_core() {
    local original=$1 pkg=$2 archive=$3 dir=$4
    env -i PATH=/usr/bin:/bin:/usr/sbin:/sbin HOME="$work" "$work/makotoc" emit-core "$pkg" > "$dir/emitted"
    "$EXECUTION" release "$original" "$dir/emitted" "$archive" > "$dir/$original.json"
    build_interpreter
}

prove_execution() (
    local dir=$1 original=$2 name=$3 inventory=$4 template=$5 goal=$6
    cd "$dir"
    if [[ $name != "$original" ]]; then
        "$EXECUTION" mutate "$name" "$original.json" > "$name.json"
    fi
    "$work/execute" < "$name.json" > "$name.events"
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
