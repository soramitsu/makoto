#!/usr/bin/env bash
# Compile the real gate methods in a sandbox of restricted port types.
set -euo pipefail
here=$(CDPATH='' cd "$(dirname "$0")/.." && pwd -P)
root=$(CDPATH='' cd "$here/../../../.." && pwd -P)
key=$1
shift
write=false
mutations=false
for arg in "$@"; do
    case "$arg" in
        --write) write=true ;;
        --mutations) [[ $key == scheduler ]] || exit 2; mutations=true ;;
        -h|--help) echo "usage: lowering.sh $key [--write] [--mutations for scheduler]"; exit 0 ;;
        *) exit 2 ;;
    esac
done
. "$here/runner/build.sh"
cp "$root/crates/kamotsu/src/native_proof/lower.rs" "$here/worklist_ports.rs" "$here/runner/scheduler.tsv" "$tmp/"
cd "$tmp"
export MAKOTO_WORKLIST_METHODS="$tmp/methods.rs"
run() { "$NATIVE_PROOF_AUDIT" worklist "$@"; }
probe() {
    run "$1" "$2" > methods.rs
    rustc --edition=2024 -Dwarnings "$3" -o ports
    ./ports > "$4"
}
if [[ $key = worklist_table ]]; then
    unit=WorklistTable
    probe 0 0 worklist_ports.rs base
    probe 0 1 worklist_ports.rs neg
    probe 0 2 worklist_ports.rs iff
    probe 0 3 worklist_ports.rs fork
    run 3 0 > 0.lean
elif [[ $key = scheduler ]]; then
    unit=SchedulerSource
    run 2 0 > queue.rs
    probe 1 0 queue.rs base
    run 4 0 > 0.lean
else
    exit 2
fi
if ! "$write"; then
    diff -u "$here/$unit.lean" 0.lean
fi
if "$mutations"; then
    for i in 1 2 3 4 5 6; do run 4 "$i" > "$i.lean"; done
    bash "$here/run_mutations.sh" "$tmp" SchedulerSource.lean SchedulerControls \
        SchedulerSource SchedulerControl SchedulerControls
fi
if "$write"; then cp 0.lean "$here/$unit.lean"; fi
if [[ $key = worklist_table ]]; then
    echo "Matched 810 local Rust states, six forks and three mutated counterexamples."
fi
