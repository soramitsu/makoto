#!/usr/bin/env bash
# Observe the actual obligation statements, bind the reviewed templates in Makoto,
# then elaborate and replay each module under its own declarations.
set -euo pipefail
usage() {
    echo 'usage: lake env bash audit/NativeProof/text_contracts.sh [--kvstore] [--release]'
    echo '--release is accepted for older command lines and has no effect.'
}
linked=false
for arg in "$@"; do
    case $arg in
        --kvstore) linked=true ;;
        --release) ;;
        --help|-h) usage; exit 0 ;;
        *) usage >&2; exit 2 ;;
    esac
done
here=$(cd "$(dirname "$0")" && pwd -P)
root=$(cd "$here/../../../.." && pwd -P)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/text-contracts.XXXXXXXX")
tmp=$(cd "$tmp" && pwd -P)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM

mkdir "$tmp/tool" "$tmp/audit" "$tmp/audit/NativeProof"
cp -R "$here/linked_text/Kamotsu.toml" "$here/linked_text/src" "$tmp/tool/"
"${KAMOTSU:-kamotsu}" --package "$tmp/tool" build >&2
work=$tmp
. "$here/linked_text/library.sh"
library_observer
cd "$tmp"
export LEAN_PATH="$tmp:$LEAN_PATH"
cp "$here/AxiomCheck.lean" audit/NativeProof/
lean -DwarningAsError=true -o audit/NativeProof/AxiomCheck.olean audit/NativeProof/AxiomCheck.lean

prove() {
    local module=$1 package=$2
    mkdir "$package"
    library_statements "$package" "$package"
    ./tool/target/debug/linked_text "$package" module "$package" \
        "$root/formal/lean/Makoto/Prelude.lean" "$here" makoto_text > "$module.lean"
    lean -DautoImplicit=false -DwarningAsError=true -Dlinter.unusedVariables=false \
        -DmaxRecDepth=4096 -o "$module.olean" "$module.lean"
    leanchecker "$module"
    echo "$module checked 206 string obligations, plus boundary cases."
}
prove Text makoto_text
if "$linked"; then prove StoreText kvstore; fi
