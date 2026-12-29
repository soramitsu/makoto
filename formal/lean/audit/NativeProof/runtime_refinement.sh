#!/usr/bin/env bash
# Derive the accepting result, then independently compile each changed
# Lean model and require its consumer to fail at the prescribed module.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
root=$(cd "$here/../../../.." && pwd -P)
usage() { echo "usage: $0 [--write] [--mutations]"; }
write=0
mutations=0
for flag in "$@"; do
    case "$flag" in
        --write) write=1 ;;
        --mutations) mutations=1 ;;
        --help|-h) usage; exit 0 ;;
        *) usage >&2; exit 2 ;;
    esac
done
work=$(mktemp -d "${TMPDIR:-/tmp}/runtime-refinement.XXXXXXXX")
work=$(cd "$work" && pwd -P)
trap 'rm -r "$work"' EXIT
trap 'exit 1' INT TERM HUP
data="$here/runtime_refinement"
if [[ -z ${RUNTIME_REFINEMENT:-} ]]; then
    mkdir "$work/reader"
    cp -R "$data"/{Kamotsu.toml,src} "$work/reader/"
    "${KAMOTSU:-kamotsu}" --package "$work/reader" build >&2
    RUNTIME_REFINEMENT=$work/reader/target/debug/runtime_refinement
elif [[ $RUNTIME_REFINEMENT != /* ]]; then
    RUNTIME_REFINEMENT="$PWD/$RUNTIME_REFINEMENT"
fi
inputs=("$root/crates/makoto-core/src" "$root/crates/makoto-interp/src"
        "$root/crates/kamotsu/src/native_proof/kernel.rs" "$data/guards.rs.in"
        "$here/runtime_frames/guards.rs.in" "$data/source.lean.in")
file=RuntimeRefinementSource.lean
if (( mutations )); then
    (cd "$work" && "$RUNTIME_REFINEMENT" mutations "${inputs[@]}" \
        "$data/refusals.json" "$data/mutations.json")
else
    "$RUNTIME_REFINEMENT" source "${inputs[@]}" > "$work/0.lean"
fi
if (( write )); then cp "$work/0.lean" "$here/$file"
else cmp "$work/0.lean" "$here/$file"; fi
if (( mutations )); then
    bash "$here/run_mutations.sh" "$work" "$file" RuntimeRefinement \
        RuntimeRefinementSource RuntimeRefinement
fi
echo "Matched the listed interpreter source facts and the accepting outcome."
