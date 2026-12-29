#!/usr/bin/env bash
# Called from the kernel qualification after Observed and Control have
# passed Lean and leanchecker. Keep their exact module paths and tools.
set -euo pipefail
here=$(CDPATH='' cd "$(dirname "$0")/.." && pwd -P)
work=$(CDPATH='' cd "$1" && pwd -P)
lean=$2
checker=$3
if [[ -z ${CORE_DECODER:-} ]]; then
    source "$here/core_decoder/build.sh"
    build_kernel_tool core_decoder
    CORE_DECODER=$work/core_decoder/target/debug/core_decoder
fi
last=$("$CORE_DECODER" "$work/captured.json" "$work/ids.json" "$here/core_decoder/DecodedCore.lean.in" "$work")
[[ $last =~ ^(0|[1-9][0-9]*)$ ]] || exit 1
cd "$work"
replay() {
    "$lean" -j2 -DwarningAsError=true -o "$1.olean" "$1.lean"
    "$checker" "$1"
}
for ((i=0;i<=last;i++)); do replay "CoreBytes$i"; done
replay DecodedCore
cmp captured.json audit-original.json
cmp expected-tag.json audit-tag.json
cmp expected-body.json audit-body.json
echo 'Independently decoded the captured Core bytes, matched all four typed bodies and their function IDs, proved the signed matrix theorem from the decoded program, and rejected both serialized mutations.'
