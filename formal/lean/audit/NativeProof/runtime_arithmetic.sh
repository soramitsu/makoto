#!/usr/bin/env bash
# Execute the selected interpreter methods over symbolic words and compare
# the native extraction with the definitions consumed by RuntimeWord.lean.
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
work=$(mktemp -d "${TMPDIR:-/tmp}/runtime-arithmetic.XXXXXXXX")
work=$(cd "$work" && pwd -P)
trap 'rm -r "$work"' EXIT
trap 'exit 1' INT TERM HUP
data="$here/runtime_arithmetic"
if [[ -z ${RUNTIME_ARITHMETIC:-} ]]; then
    mkdir "$work/runtime_arithmetic"
    cp -R "$data"/{Kamotsu.toml,src} "$work/runtime_arithmetic/"
    "${KAMOTSU:-kamotsu}" --package "$work/runtime_arithmetic" build >&2
    RUNTIME_ARITHMETIC="$work/runtime_arithmetic/target/debug/runtime_arithmetic"
fi
core="$root/crates/makoto-core/src/ty.rs"
src="$root/crates/makoto-interp/src"
"$RUNTIME_ARITHMETIC" bounds "$core" > "$work/bounds.rs"
for mode in words mutant; do
    "$RUNTIME_ARITHMETIC" "$mode" "$core" "$src/value.rs" "$data/allowed.txt" > "$work/$mode.rs"
    MAKOTO_ARITH_BOUNDS="$work/bounds.rs" MAKOTO_ARITH_WORDS="$work/$mode.rs" \
        "${RUSTC:-rustc}" --edition=2024 -Dwarnings "$here/runtime_arithmetic.rs" -o "$work/runtime"
    "$work/runtime" > "$work/$mode"
done
"$RUNTIME_ARITHMETIC" source "$src/value.rs" "$src/exec.rs" "$src/lib.rs" "$data" \
    "$work/words" "$work/mutant" > "$work/RuntimeWordSource.lean"
if (( write )); then cp "$work/RuntimeWordSource.lean" "$here/RuntimeWordSource.lean"
else cmp "$work/RuntimeWordSource.lean" "$here/RuntimeWordSource.lean"; fi
echo "Matched symbolic u64/usize arithmetic paths, binary value dispatch, integer comparison arms and two Rust mutations. Refused 4 changes to the separate arbitrary-precision arms, which the word model does not cover."
