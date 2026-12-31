#!/usr/bin/env bash
# Assemble the linked store proof, replay it, then check the two false edges.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
usage() {
    echo "usage: $0 [--release] [--coverage REPORT | --coverage-only REPORT] [--kamotsu COMPILER] [--traces FILE]"
    echo '--release selects optimized Rust libraries for the element layout observers.'
}
invalid() { usage >&2; exit 2; }
report=
compiler=
traces=
release=
only=0
while (( $# )); do
    case $1 in
        --release) [[ ! $release ]] || invalid
            release=--release; shift ;;
        --coverage|--coverage-only) [[ $# -ge 2 && ! $report && -f $2 ]] || invalid
            if [[ $1 == --coverage-only ]]; then only=1; fi
            report=$2; shift 2 ;;
        --kamotsu) [[ $# -ge 2 && ! $compiler && -x $2 ]] || invalid
            compiler=$2; shift 2 ;;
        --traces) [[ $# -ge 2 && ! $traces && $2 && ! -e $2 && ! -L $2 ]] || invalid
            traces=$2; shift 2 ;;
        --help|-h) usage; exit 0 ;;
        *) invalid ;;
    esac
done
[[ ! $traces || $only == 0 ]] || invalid
[[ ( $report && $compiler ) || ( ! $report && ! $compiler ) ]] || invalid
work=$(mktemp -d "${TMPDIR:-/tmp}/kvstore-decrease.XXXXXXXX")
work=$(cd "$work" && pwd -P)
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
build() {
    local name=$1
    mkdir "$work/$name"
    cp -R "$here/$name"/{Kamotsu.toml,src} "$work/$name/"
    "${KAMOTSU:-kamotsu}" --package "$work/$name" build >&2
}
if [[ -z ${LINKED_TEXT:-} ]]; then
    build linked_text
    export LINKED_TEXT="$work/linked_text/target/debug/linked_text"
fi
bash "$here/linked_text/observe.sh" "$work" > "$work/checked"
cmp "$work/Defs.lean" "$work/checked"
if [[ $report ]]; then
    bash "$here/linked_coverage/check.sh" kvstore "$work" "$compiler" "$report"
fi
(
    cd "$work"
    "$LINKED_TEXT" kvstore store-sources "$work" "$here/../../Makoto/Prelude.lean" \
        "$here" "$here/linked_text/store.json" > Descent.lean
)
if (( only )); then
    echo "Checked linked declarations and theorem statement identities. Lean proofs were skipped."
    exit 0
fi
if [[ -z ${RESERVE_AUDIT:-} ]]; then
    build reserve_audit
    export RESERVE_AUDIT="$work/reserve_audit/target/debug/reserve_audit"
fi
if [[ -z ${DEMO_PROJECTION:-} ]]; then
    build demo_projection
    export DEMO_PROJECTION="$work/demo_projection/target/debug/demo_projection"
fi
if [[ -z ${RETRY_LEDGER:-} ]]; then
    build retry_ledger
    export RETRY_LEDGER="$work/retry_ledger/target/debug/retry_ledger"
fi
(
    cd "$work"
    export LEAN_PATH="$work:${LEAN_PATH:?run under lake env}"
    opts=(-DautoImplicit=false -Dlinter.unusedVariables=false -DmaxRecDepth=4096 -DwarningAsError=true)
    prove() {
        local name=$1
        if [[ $# == 2 ]]; then "$RETRY_LEDGER" lean-source "$2" > "$name.lean"; fi
        lean "${opts[@]}" -o "$name.olean" "$name.lean"
        leanchecker "$name"
    }
    mkdir -p audit/NativeProof
    cp "$here/AxiomCheck.lean" audit/NativeProof/
    lean -DwarningAsError=true -o audit/NativeProof/AxiomCheck.olean audit/NativeProof/AxiomCheck.lean
    for mode in byte_reserve wide_reserve; do
        bash "$here/reserve_audit/check.sh" "$mode" --c "$work/process.c"
    done
    for model in ByteReserve WideReserve LayoutArithmetic ElementLayout LayoutCache; do
        base=audit/NativeProof/$model
        cp "$here/$model.lean" "$base.lean"
        lean -DautoImplicit=false -DwarningAsError=true -o "$base.olean" "$base.lean"
        leanchecker "audit.NativeProof.$model"
    done
    bash "$here/layout_cases/check.sh" --store "$work" --models "$work" $release
    bash "$here/table_projection/check.sh" --core "$work/core.json" --module GetAllocation > get
    prove GetAllocation get
    echo "Checked get, both measured copies, selected bytes and reservation traces. Rejected eight dataflow changes and distinguished two inverted guards and a false miss."
    prove ReadReserve "$here/ReadReserve.lean.inc"
    prove Descent
    bash "$here/demo_projection/check.sh" --history "$work" --traces > projected
    bash "$here/demo_projection/check.sh" --history "$work" --module DemoExecution > demo
    prove DemoExecution demo
    echo "Checked the comparison loop, all caller paths and 29 Core traces. Rejected four changed loops and confirmed two caller counterexamples."
    prove ReadDisplay "$here/ReadDisplay.lean.inc"
    for name in Inverted Weak; do
        code=0
        lean "${opts[@]}" "$name.lean" > "$name.log" || code=$?
        if [[ $code != 1 ]] || ! "$LINKED_TEXT" kvstore store-rejection "$name.lean" "$name.log" "$name"; then
            cat "$name.log" >&2
            echo "expected rejection of $name at omega" >&2
            exit 1
        fi
    done
)
if [[ $traces ]]; then (set -C; cat "$work/projected" > "$traces"); fi
echo "Checked native admission of the three store folds, refusal of four source mutations, production replay descent, weak and inverse controls, the original termination goal and twelve history helper obligations, the emitted replay_one and rollback_insert/delete statements, restoration at every key, conditional origin preservation, incorrect saved values, both table search lemmas, both try_get_clone return sites, all 42 goals of nine collection examples, eight table update lemma conclusions, all 95 HashMap operation goals including the ten return goals, 49 map and sequence obligations from 21 helpers, and all 340 obligations of module kvstore, including all 23 undo obligations and all 71 goals of its 13 examples. Checked all 74 caller obligations in main, including 24 for undo."
