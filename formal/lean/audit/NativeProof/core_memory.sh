#!/usr/bin/env bash
# Run only after DecodedCore has passed. The observer prints the program that
# the production module np_audited holds for its interpreter.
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
. "$here/production/tools.sh"
# The module is copied byte for byte with a read-only accessor appended.
{
    cat "$root/toolchain/nativeproof/np_audited.mkt"
    printf '%s\n' '' 'pub fn entry(k: &Kernel) -> u64 { k.contradiction }'
} > "$work/np_audited.mkt"
production_observer core_memory CORE_MEMORY "np_audited=$work/np_audited"
# np_audited refuses a program without the audited digest.
observe() { "$CORE_MEMORY" "$1" "$here/scalar_sources/fixture/core.json"; }
cd "$work"
observe original > original
for label in opcode operands arguments branch; do
    observe "$label" > "$label" 2> "$label.log"
done
status=0
observe callee > callee 2> callee.log || status=$?
if [[ $status != 1 || -s callee ]] || ! grep -Fxq 'unexpected reachable function main::different_greater' callee.log; then
    echo "The interpreter observer did not name the unexpected reachable callee (status $status)" >&2
    exit 1
fi
"$LIVE_KERNEL" "$work" "$here/live_kernel" > LiveKernel.lean
"$lean" -j2 -DwarningAsError=true -o LiveKernel.olean LiveKernel.lean
"$checker" LiveKernel
echo "Independently matched the interpreter's four reachable typed functions and entry ID in memory, proved their matrix theorem, distinguished four well-typed program changes and refused a fifth callee."
