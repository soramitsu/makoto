#!/usr/bin/env bash
# Observe the actual Ukehi statements, bind the reviewed templates in Makoto,
# then elaborate and replay each module under its own declarations.
set -euo pipefail
usage() {
    echo 'usage: lake env bash audit/NativeProof/text_contracts.sh [--kvstore] [--release]'
}
linked=false
cargo_args=(build --locked --offline --message-format=json -p makoto-front -p ukehi)
for arg in "$@"; do
    case $arg in
        --kvstore) linked=true ;;
        --release) cargo_args+=(--release) ;;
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
(
    cd "$root"
    cargo "${cargo_args[@]}" > "$tmp/artifacts"
    library() {
        jq -ers --arg name "$1" '
            [.[] | select(.reason == "compiler-artifact" and .target.name == $name)
            | .filenames[] | select(endswith(".rlib"))] | last' "$tmp/artifacts"
    }
    front=$(library makoto_front)
    validate=$(library makoto_validate)
    ukehi=$(library ukehi)
    rustc --edition=2021 -Dwarnings "$here/text_contracts.rs" -o "$tmp/observe" \
        -L "dependency=$(dirname "$validate")" --extern "makoto_front=$front" \
        --extern "makoto_validate=$validate" \
        --extern "ukehi=$ukehi"
)
cd "$tmp"
export LEAN_PATH="$tmp:$LEAN_PATH"
cp "$here/AxiomCheck.lean" audit/NativeProof/
lean -DwarningAsError=true -o audit/NativeProof/AxiomCheck.olean audit/NativeProof/AxiomCheck.lean

prove() {
    local module=$1 package=$2
    shift 2
    mkdir "$package"
    ./observe "$package" "$package" "$@"
    ./tool/target/debug/linked_text "$package" module "$package" \
        "$root/formal/lean/Makoto/Prelude.lean" "$here" makoto_text > "$module.lean"
    lean -DautoImplicit=false -DwarningAsError=true -Dlinter.unusedVariables=false \
        -DmaxRecDepth=4096 -o "$module.olean" "$module.lean"
    leanchecker "$module"
    echo "$module checked 206 string obligations, plus boundary cases."
}
# The Rust observer gets each source directory in bytewise lexical order.
export LC_ALL=C
sources=("$root"/std/text/src/*.mkt)
prove Text makoto_text "${sources[@]}"
if "$linked"; then
    prove StoreText kvstore "${sources[@]}" "$root"/std/collections/src/*.mkt \
        "$root"/examples/0.2/kvstore/src/*.mkt
fi
