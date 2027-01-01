# Build the three readers once for the five-case suite. Each case still
# uses fresh observations, a private package and independent Lean objects.
source "$here/core_decoder/build.sh"
build_dag_tools() {
    if [[ -z ${KERNEL_MODEL:-} ]]; then
        build_kernel_tool kernel_model
        export KERNEL_MODEL=$work/kernel_model/target/debug/kernel_model
    fi
    if [[ -z ${KERNEL_CASES:-} ]]; then
        build_kernel_tool kernel_cases
        export KERNEL_CASES=$work/kernel_cases/target/debug/kernel_cases
    fi
    if [[ -z ${DAG_REPLAY:-} ]]; then
        build_kernel_tool dag_replay
        export DAG_REPLAY=$work/dag_replay/target/debug/dag_replay
    fi
    . "$here/production/tools.sh"
    if [[ -n $harness ]]; then PROOF_OBSERVE=$harness; fi
    production_proof_observer
}
