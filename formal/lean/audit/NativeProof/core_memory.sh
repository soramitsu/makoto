#!/usr/bin/env bash
# Run only after DecodedCore has passed. Cargo selects the three actual
# libraries. No serialized Core passes through this observer.
set -euo pipefail
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
root=$(CDPATH='' cd "$here/../../../.." && pwd -P)
work=$(CDPATH='' cd "$1" && pwd -P)
lean=$2
checker=$3
if [[ -z ${LIVE_KERNEL:-} ]]; then
    source "$here/core_decoder/build.sh"
    build_kernel_tool live_kernel
    LIVE_KERNEL=$work/live_kernel/target/debug/live_kernel
fi
(cd "$root" && cargo build --locked --offline -p kamotsu --lib --message-format=json-render-diagnostics) \
    > "$work/cargo.jsonl"
kernel=$root/crates/kamotsu/src/native_proof
cp "$kernel/kernel.mkt" "$work/kernel.mkt"
cp "$kernel/kernel.rs" "$work/kernel.rs"
cat >> "$work/kernel.rs" <<'RUST'

pub(super) fn borrow_live() -> Result<(&'static Program, FnId), String> {
    let installed = kernel()?;
    Ok((installed.interpreter.program(), installed.contradiction))
}
RUST
cp "$here/core_memory.rs" "$work/observer.rs"
bash "$here/interpreter_driver.sh" --core-memory "$work/cargo.jsonl" "$work/observer.rs" "$work/memory-observer"
cd "$work"
./memory-observer original > original
for label in opcode operands arguments branch; do
    ./memory-observer "$label" > "$label" 2> "$label.log"
done
if ./memory-observer callee > callee 2> callee.log; then
    echo 'The interpreter observer accepted an unexpected reachable callee' >&2
    exit 1
fi
"$LIVE_KERNEL" "$work" "$here/live_kernel" > LiveKernel.lean
"$lean" -j2 -DwarningAsError=true -o LiveKernel.olean LiveKernel.lean
"$checker" LiveKernel
echo "Independently matched the borrowed interpreter's four reachable typed functions and entry ID, proved their matrix theorem, distinguished four well-typed program changes and refused a fifth callee."
