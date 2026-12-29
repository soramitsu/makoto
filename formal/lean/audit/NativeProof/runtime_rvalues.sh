#!/usr/bin/env bash
# Check slot transfers and machine arithmetic, then emit the Lean operations.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
root=$(cd "$here/../../../.." && pwd -P)
usage() { echo "usage: $0 [--write]"; }
write=0
for flag in "$@"; do
    case "$flag" in
        --write) write=1 ;;
        --help|-h) usage; exit 0 ;;
        *) usage >&2; exit 2 ;;
    esac
done
work=$(mktemp -d "${TMPDIR:-/tmp}/runtime-values.XXXXXXXX")
work=$(cd "$work" && pwd -P)
trap 'rm -r "$work"' EXIT
trap 'exit 1' INT TERM HUP
if [[ -z ${RUNTIME_RVALUES:-} ]]; then
    mkdir "$work/runtime_rvalues"
    cp -R "$here/runtime_rvalues"/{Kamotsu.toml,src} "$work/runtime_rvalues/"
    "${KAMOTSU:-kamotsu}" --package "$work/runtime_rvalues" build >&2
    RUNTIME_RVALUES="$work/runtime_rvalues/target/debug/runtime_rvalues"
fi
src="$root/crates/makoto-interp/src"
"$RUNTIME_RVALUES" source "$src/value.rs" "$src/exec.rs" "$here" \
    "$root/crates/makoto-core/src/ty.rs" > "$work/RuntimeBitsSource.lean"
if (( write )); then cp "$work/RuntimeBitsSource.lean" "$here/RuntimeBitsSource.lean"
else cmp "$work/RuntimeBitsSource.lean" "$here/RuntimeBitsSource.lean"; fi
echo "Matched arithmetic, aggregates and whole-slot transfers. Lifted a reversed shift and rejected 9 slot mutants and one carrier mutant. Arbitrary-precision arms are matched as text outside the lifted word operations."
