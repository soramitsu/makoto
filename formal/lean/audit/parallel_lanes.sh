#!/usr/bin/env bash
# Replay ordinary and release C against the observer's published Ukehi
# declarations for all combinations of fixed/runtime and scalar/paired input.
set -euo pipefail
. "$(dirname "$0")/parallel/run.sh"
. "$here/stages.sh"
. "$here/ranges.sh"
. "$here/fallback.sh"
. "$here/lanes.sh"
. "$here/pipeline.sh"
usage() { echo 'usage: parallel_lanes.sh [--makotoc FILE] [--observer FILE] [--work-dir NEW_DIRECTORY]'; }
tool=${MAKOTO_AUDIT_MAKOTOC:-}
observer=${MAKOTO_AUDIT_OBSERVER:-}
work=${MAKOTO_AUDIT_WORK_DIR:-}
while (($#)); do
    case $1 in
        -h|--help) usage; exit ;;
        --makotoc|--observer|--work-dir)
            [[ $# -ge 2 && -n $2 ]] || { usage >&2; exit 2; }
            case $1 in
                --makotoc) tool=$2 ;;
                --observer) observer=$2 ;;
                --work-dir) work=$2 ;;
            esac
            shift 2 ;;
        *) usage >&2; exit 2 ;;
    esac
done
prepare
compiler
(cd "$formal" && lake build --wfail Makoto.Proof.Word Makoto.Proof.Termination)

# Keep the publication observer and all of its transitive dependencies on
# the compiler's workspace lock. Cargo selects the complete link closure.
if [[ -z $observer ]]; then
    sh "$audit/NativeProof/compile_observer.sh" "$work" \
        "$audit/NativeProof/pointwise_publication.rs" pointwise-publication
    observer=$work/pointwise-publication
else
    observer=$(absolute "$observer")
fi
[[ -x $observer ]] || abort "missing publication observer $observer"

for variant in runtime fixed; do
    if [[ $variant == runtime ]]; then runtime=1; else runtime=0; fi
    mode=$work/$variant
    for arity in 1 2; do
        folder=$mode/inputs$arity
        emit_map
        context
        range_probe
        control_witnesses > "$folder/ControlWitnesses.lean"
    done
    export LEAN_PATH="$mode:$imports"
    shared_modules
    for arity in 1 2; do
        folder=$mode/inputs$arity
        context
        pipeline_controls
    done
    for arity in 1 2; do
        folder=$mode/inputs$arity
        context
        mkdir "$folder/MakotoPkg"
        "$observer" "$folder/pkg" "$folder/MakotoPkg/Defs.lean" "$folder/observed.json"
        cp "$audit/$module.lean" "$folder/"
        export LEAN_PATH="$folder:$mode:$imports"
        prove "$folder" MakotoPkg/Defs
        prove "$folder" "$module"
        write_proofs
        replay_cases
    done
done
