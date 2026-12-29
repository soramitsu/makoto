#!/usr/bin/env bash
# Run the two projections independently against the same reviewed methods.
set -euo pipefail
here=$(cd "$(dirname "$0")/.." && pwd -P)
root=$(cd "$here/../../../.." && pwd -P)
mode=${1:-}
case "$mode" in frames|entry) shift ;; *) exit 2 ;; esac
usage() { echo "usage: runtime_$mode.sh [--write]"; }
write=0
for flag in "$@"; do
    case "$flag" in
        --write) write=1 ;;
        --help|-h) usage; exit 0 ;;
        *) usage >&2; exit 2 ;;
    esac
done
work=$(mktemp -d "${TMPDIR:-/tmp}/runtime-$mode.XXXXXXXX")
work=$(cd "$work" && pwd -P)
trap 'rm -r "$work"' EXIT
trap 'exit 1' INT TERM HUP
build() {
    mkdir "$work/$1"
    cp -R "$here/$1"/{Kamotsu.toml,src} "$work/$1/"
    "${KAMOTSU:-kamotsu}" --package "$work/$1" build >&2
}
if [[ -z ${RUNTIME_FRAMES:-} ]]; then
    build runtime_frames
    RUNTIME_FRAMES=$work/runtime_frames/target/debug/runtime_frames
fi
src=$root/crates/makoto-interp/src
data=$here/runtime_frames
args=("$data/guards.rs.in" "$src/exec/fold.rs" "$src/exec.rs")
if [[ $mode = frames ]]; then
    if [[ -z ${RUNTIME_RVALUES:-} ]]; then
        build runtime_rvalues
        RUNTIME_RVALUES=$work/runtime_rvalues/target/debug/runtime_rvalues
    fi
    "$RUNTIME_RVALUES" slots "$src/value.rs" "$src/exec.rs" "$here"
    core=$root/crates/makoto-core/src
    args+=("$core/exec.rs" "$core/ty.rs" "$src/value.rs" \
           "$data/mutants.json" "$data/fold_mutants.json" "$data/frames.lean.in")
    file=FrameSource.lean
    summary='Matched slots, single-index places and frame scheduling. Rejected 17 frame and 4 fold mutants and lifted the bounds mutant.'
else
    args+=("$src/lib.rs" "$src/sched.rs" "$src/value.rs" \
           "$root/crates/kamotsu/src/native_proof/kernel.rs" "$here/runtime_rvalues/rvalue.rs.in" \
           "$data/entry_mutants.json" "$data/entry.lean.in")
    file=RuntimeEntrySource.lean
    summary='Matched argument binding, production invocation and outcome gates. Rejected 19 controls and lifted the wrong step limit.'
fi
"$RUNTIME_FRAMES" "$mode" "${args[@]}" > "$work/$file"
if (( write )); then cp "$work/$file" "$here/$file"
else cmp "$work/$file" "$here/$file"; fi
echo "$summary"
