#!/usr/bin/env bash
# Capture the production lowering graphs under the requested selector, from
# given evidence or from a new release of the package.
# The Makoto readers independently prepare the corresponding Lean terms.
set -euo pipefail
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
formal=$(CDPATH='' cd "$here/../.." && pwd -P)
root=$(CDPATH='' cd "$formal/../.." && pwd -P)
usage() {
    echo 'Usage: dag_witness.sh --package PATH --goal ID (--release | --selector NAME | --evidence FILE)'
    echo '       [--source-bridge FILE] [--controls] [--harness FILE] [--runner FILE] [--lean-path PATH]'
}
package=
goal=
mode=
selection=-
selector=
evidence=
bridge=
harness=
runner=
method=generate
modules=$formal/.lake/build/lib/lean
while [[ $# -gt 0 ]]; do
    case "$1" in
        --package) package=$2; shift 2 ;;
        --goal) goal=$2; shift 2 ;;
        --release|--evidence|--selector)
            [[ -z $mode ]] || { usage >&2; exit 2; }
            mode=$1
            case "$mode" in
                --release) shift ;;
                --evidence) evidence=$2; shift 2 ;;
                --selector) selector=$2; selection=$2; shift 2 ;;
            esac ;;
        --source-bridge) bridge=$2; shift 2 ;;
        --harness) harness=$2; shift 2 ;;
        --runner) runner=$2; shift 2 ;;
        --lean-path) modules=$2; shift 2 ;;
        --controls) method=controls; shift ;;
        -h|--help) usage; exit 0 ;;
        *) usage >&2; exit 2 ;;
    esac
done
[[ -n $mode && -n $goal && -n $package ]] || { usage >&2; exit 2; }
package=$(CDPATH='' cd "$package" && pwd -P)
case $modules in /*) ;; *) modules=$PWD/$modules ;; esac
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-lowering-replay.XXXXXXXX")
work=$(CDPATH='' cd "$work" && pwd -P)
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
mkdir "$work/MakotoPkg" "$work/model"
if [[ -n $bridge ]]; then cp "$bridge" "$work/bridge"; else : > "$work/bridge"; fi
if [[ $mode == --evidence ]]; then
    [[ -f $evidence ]] || exit 1
    case $evidence in /*) ;; *) evidence=$PWD/$evidence ;; esac
else
    evidence=$work/selected.evidence
fi
source "$here/dag_replay/tools.sh"
build_dag_tools
replay() {
    production_observe replay --output "$work/trace.json" --package "$package" --goal "$goal" "$@"
}
case $mode in
    --selector) replay --selector "$selector" --witness "$evidence" ;;
    --evidence)
        # Evidence binds the build of the checker that the lock records.
        build=$(sed -n '/^\[toolchain\.kernel\]/,/^$/s/^build = "\(sha256:[0-9a-f]*\)"$/\1/p' "$package/Kamotsu.lock")
        replay --evidence "$evidence" --build "$build" ;;
    --release)
        mkdir "$work/release"
        (cd "$package" && tar -cf - --exclude ./target .) | tar -xf - -C "$work/release"
        "${KAMOTSU:-kamotsu}" --package "$work/release" build --release --unreviewed >&2
        released=("$work/release/target/release/"*.ofuda)
        [[ ${#released[@]} == 1 && -f ${released[0]} ]] || exit 1
        address=$(jq -er --arg goal "$goal" '[.obligations[] | select(.id == $goal) | .evidence]
            | if length == 1 and (.[0] | test("^sha256:[0-9a-f]{64}$")) then .[0][7:] else error("no evidence") end' "${released[0]}")
        cp "${released[0]%.ofuda}.evidence/$address" "$evidence"
        replay --archive "${released[0]}" ;;
esac
count=$("$DAG_REPLAY" stage "$work" "$goal" "$selection")
[[ $count =~ ^(0|[1-9][0-9]*)$ ]] || exit 1
"$KERNEL_MODEL" pinned "$work/frame" "$root/toolchain/nativeproof/np_audited.mkt" \
    "$here/dag_replay/Header.lean.in" "$work/model" > "$work/pin"
cat "$work/pin"
if [[ -n $runner ]]; then
    "$runner" --core > "$work/independent"
    cmp "$work/frame" "$work/independent"
    cat "$work/pin"
fi
for ((i=0;i<count;i++)); do
    "$KERNEL_CASES" matrix "$work/rows-$i" > "$work/call-$i"
done
"$DAG_REPLAY" "$method" "$work" "$here/dag_replay" "$here/kernel_cases/Kernel.lean.in" > "$work/report"
lean=$(cd "$formal" && lake env which lean)
checker=$(cd "$formal" && lake env which leanchecker)
cd "$work"
export LEAN_PATH="$work:$modules:$formal/.lake/build/lib/lean"
for module in Matched MakotoPkg/Defs Matrices Checked; do
    option=
    if [[ $module == MakotoPkg/Defs ]]; then option=-Dlinter.unusedVariables=false; fi
    "$lean" -j2 -DwarningAsError=true $option -o "$module.olean" "$module.lean"
    "$checker" "${module//\//.}"
done
refuse() {
    if "$lean" -j2 -DwarningAsError=true "$1.lean" > "$1.log" 2>&1; then
        echo "Lean accepted $1" >&2
        exit 1
    fi
    grep -Fq "$2" "$1.log" || { cat "$1.log" >&2; exit 1; }
}
if [[ $method == controls ]]; then
    if [[ -e DroppedBranch.lean ]]; then
        refuse DroppedBranch 'error: `grind` failed'
    else
        refuse WrongClass 'omega could not prove'
    fi
    refuse WrongWeights 'is false'
fi
cat report
