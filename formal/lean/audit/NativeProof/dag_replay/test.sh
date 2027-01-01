#!/usr/bin/env bash
# Check the printers with fixed, reduced observations. dag_cases.sh
# additionally binds fresh Core bytes and checks the proofs with Lean.
set -euo pipefail
here=$(CDPATH='' cd "$(dirname "$0")/.." && pwd -P)
fixture=$here/dag_replay/fixture
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-dag-printers.XXXXXXXX")
work=$(CDPATH='' cd "$work" && pwd -P)
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
source "$here/core_decoder/build.sh"
if [[ -z ${DAG_REPLAY:-} ]]; then
    build_kernel_tool dag_replay
    DAG_REPLAY=$work/dag_replay/target/debug/dag_replay
fi
if [[ -z ${KERNEL_CASES:-} ]]; then
    build_kernel_tool kernel_cases
    KERNEL_CASES=$work/kernel_cases/target/debug/kernel_cases
fi
render() {
    local dir=$1 n
    mkdir -p "$dir/MakotoPkg" "$dir/model" || return 1
    echo '{"add_at":5,"add_product":6,"greater":7,"contradiction":8}' | tr -d '\n' > "$dir/model/ids.json"
    : > "$dir/model/Matched.lean"
    : > "$dir/bridge"
    n=$("$DAG_REPLAY" stage "$dir" 'balance::lower#d.lemma.1' -) || return 1
    for ((i=0;i<n;i++)); do "$KERNEL_CASES" matrix "$dir/rows-$i" > "$dir/call-$i" || return 1; done
    "$DAG_REPLAY" controls "$dir" "$here/dag_replay" "$here/kernel_cases/Kernel.lean.in"
}
for name in direct recursive; do
    mkdir "$work/$name"
    cp "$fixture/$name.json" "$work/$name/trace.json"
    render "$work/$name" > "$work/$name/report"
    (cd "$work/$name" && shasum -a 256 -c "$fixture/$name.sha256")
    [[ -s $work/$name/WrongWeights.lean ]] || exit 1
done
[[ -s $work/direct/DroppedBranch.lean && -s $work/recursive/WrongClass.lean ]] || exit 1
refuse() {
    local dir
    dir=$(mktemp -d "$work/edited.XXXXXXXX")
    jq -c "$2" "$fixture/$1.json" > "$dir/trace.json"
    if render "$dir" > "$dir/report" 2> "$dir/error"; then
        echo "Accepted changed $1 trace with edit $2" >&2
        exit 1
    fi
    [[ ! -s $dir/report && ! -e $dir/Checked.lean ]] || exit 1
    grep -q 'Invalid lowering graph' "$dir/error"
}
refuse direct '.calls[0].cells[0] = 0'
refuse direct '.weights[0][0] = 4'
refuse direct '.dags[0].branches |= reverse'
refuse direct '.dags[0].columns = [0,0]'
refuse direct '.dags[0].nodes[3][1] = 3'
refuse direct '.dags[0].nodes[2] = .dags[0].nodes[1]'
refuse direct '.dags[0].roots[-1][1] = true'
refuse direct '.dags[0].goal.binders[0][0] = "1x"'
refuse direct '.statement = "True"'
refuse recursive '.classes[0].edges[0] = [0]'
refuse recursive '.classes[0].representatives[0] = 999'
refuse recursive '.classes[0].columns |= reverse'
echo 'Reproduced both arithmetic and graph modules and refused 12 changes.'
