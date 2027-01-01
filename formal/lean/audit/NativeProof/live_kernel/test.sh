#!/usr/bin/env bash
# A small rendering check. Only the full audit uses an actual interpreter
# and requires Lean to establish the generated theorems.
set -euo pipefail
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-live-kernel.XXXXXXXX")
work=$(CDPATH='' cd "$work" && pwd -P)
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [[ -z ${LIVE_KERNEL:-} ]]; then
    cp -R "$here"/{Kamotsu.toml,src} "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    LIVE_KERNEL=$work/target/debug/live_kernel
fi
printf '%s\n' '{"add_at":3,"add_product":7,"greater":9,"contradiction":11}' > "$work/ids.json"
printf 'Observed original.\n' > "$work/original"
for label in opcode operands arguments branch; do
    printf 'Observed %s.\n' "$label" > "$work/$label"
    printf 'Core validator accepted %s\n' "$label" > "$work/$label.log"
done
printf '%s\n' 'Core validator accepted callee' \
    'unexpected reachable function main::different_greater' > "$work/callee.log"
generate() {
    "$LIVE_KERNEL" "$work" "$here" > "$work/LiveKernel.lean" 2> "$work/err"
}
generate
expected=b48693a9932701bdda4a9c22840bc3ee89eb5d018498dd43535084e4d6ae15bc
(cd "$work" && echo "$expected  LiveKernel.lean" | shasum -a 256 -c -)
refuse() {
    if generate; then echo "Missing control evidence was accepted" >&2; exit 1; fi
    [[ ! -s $work/LiveKernel.lean ]] || exit 1
    grep -q 'Missing typed Core observation' "$work/err"
}
for label in opcode operands arguments branch; do
    mv "$work/$label.log" "$work/validator"
    printf 'Core validator accepted other\n' > "$work/$label.log"
    refuse
    mv "$work/validator" "$work/$label.log"
done
cp "$work/callee.log" "$work/full"
head -n 1 "$work/full" > "$work/callee.log"
refuse
tail -n 1 "$work/full" > "$work/callee.log"
refuse
echo 'Matched the rendered program and refused six incomplete or mislabeled validator reports.'
