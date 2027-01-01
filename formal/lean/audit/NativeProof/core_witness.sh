#!/usr/bin/env bash
# Replay concrete production interpreter runs against the independent
# Core, typed execution and limb semantics. Only a pinned run observes
# the interpreter's in-memory program.
set -euo pipefail
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
formal=$(CDPATH='' cd "$here/../.." && pwd -P)
root=$(CDPATH='' cd "$formal/../.." && pwd -P)
usage() {
    echo 'Usage: core_witness.sh [--runner PATH] [--candidate-core] [--matrix FILE]... [--lean-path PATH]'
}
mode=pinned
runner=
modules=$formal/.lake/build/lib/lean
matrices=("$here"/kernel_cases/matrices/*.json)
while [[ $# -gt 0 ]]; do
    case "$1" in
        --runner) runner=$2; shift 2 ;;
        --candidate-core) mode=candidate; shift ;;
        --matrix) matrices+=("$2"); shift 2 ;;
        --lean-path) modules=$2; shift 2 ;;
        -h|--help) usage; exit 0 ;;
        *) usage >&2; exit 2 ;;
    esac
done
case $modules in /*) ;; *) modules=$PWD/$modules ;; esac
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-extracted-core.XXXXXXXX")
work=$(CDPATH='' cd "$work" && pwd -P)
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
source "$here/core_decoder/build.sh"
if [[ -z ${KERNEL_MODEL:-} ]]; then
    build_kernel_tool kernel_model
    KERNEL_MODEL=$work/kernel_model/target/debug/kernel_model
fi
if [[ -z ${KERNEL_CASES:-} ]]; then
    build_kernel_tool kernel_cases
    KERNEL_CASES=$work/kernel_cases/target/debug/kernel_cases
fi
select_runner
"$runner" --core > "$work/frame"
"$KERNEL_MODEL" "$mode" "$work/frame" "$root/toolchain/nativeproof/np_audited.mkt" \
    "$here/kernel_cases/Header.lean.in" "$work"
{
    "$KERNEL_CASES" vectors
    for file in "${matrices[@]}"; do "$KERNEL_CASES" matrix "$file"; done
} > "$work/cases"
# Each request is followed by its limb reference expression. Only the
# request is sent to the production evaluator.
awk 'NR % 2' "$work/cases" | "$runner" > "$work/report"
count=$("$KERNEL_CASES" render "$work" "$here/kernel_cases")
seen_depth=false
seen_steps=false
while read -r kind limit input; do
    case $kind in
        depth) failure='ResourceLimit(CallDepth('; seen_depth=true ;;
        steps) failure='ResourceLimit(Steps('; seen_steps=true ;;
        *) exit 1 ;;
    esac
    if "$runner" "--max-$kind" "$limit" <<< "$input" > "$work/control.out" 2> "$work/control.err"; then
        echo "Interpreter accepted the reduced $kind limit" >&2
        exit 1
    fi
    grep -Fq "$failure" "$work/control.err"
done < "$work/limits"
[[ $seen_depth == true && $seen_steps == true ]] || exit 1

lean=$(cd "$formal" && lake env which lean)
checker=$(cd "$formal" && lake env which leanchecker)
export LEAN_PATH="$work:$modules:$formal/.lake/build/lib/lean"
(
    cd "$work"
    for module in Observed Control; do
        "$lean" -j2 -DwarningAsError=true -o "$module.olean" "$module.lean"
        "$checker" "$module"
    done
)
bash "$here/core_decoder/replay.sh" "$work" "$lean" "$checker"
if [[ $mode == pinned ]]; then bash "$here/core_memory.sh" "$work" "$lean" "$checker"; fi
echo "Checked $count actual verdicts, mutable values and step counts against typed execution, extracted Core and limbs, 12 symbolic paths, and universal comparison, carry addition, product accumulation and matrix contradiction."
