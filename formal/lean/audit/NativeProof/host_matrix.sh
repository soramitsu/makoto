#!/usr/bin/env bash
# Lift the actual host call and run it with the six controlled variants.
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
work=$(mktemp -d "${TMPDIR:-/tmp}/host-matrix.XXXXXXXX")
work=$(cd "$work" && pwd -P)
trap 'rm -r "$work"' EXIT
trap 'exit 1' INT TERM HUP
data="$here/host_matrix"
if [[ -z ${HOST_MATRIX:-} ]]; then
    mkdir "$work/host_matrix"
    cp -R "$data"/{Kamotsu.toml,src} "$work/host_matrix/"
    "${KAMOTSU:-kamotsu}" --package "$work/host_matrix" build >&2
    HOST_MATRIX="$work/host_matrix/target/debug/host_matrix"
fi
source=("$root/crates/kamotsu/src/native_proof/kernel.rs" "$data/check.rs.in" "$data/source.lean.in")
"$HOST_MATRIX" source "${source[@]}" > "$work/HostMatrixSource.lean"
"$HOST_MATRIX" harness "${source[@]}" "$data/changes.json" "$here/host_matrix.rs" > "$work/check.rs"
"${RUSTC:-rustc}" --edition=2021 -Dwarnings "$work/check.rs" -o "$work/check"
"$HOST_MATRIX" input > "$work/input"
for index in 0 1 2 3 4 5 6; do
    "$work/check" "$index" < "$work/input" > "$work/$index"
done
"$HOST_MATRIX" observed "$work/input" "$work" > "$work/summary"
if (( write )); then cp "$work/HostMatrixSource.lean" "$here/HostMatrixSource.lean"
else cmp "$work/HostMatrixSource.lean" "$here/HostMatrixSource.lean"; fi
cat "$work/summary"
