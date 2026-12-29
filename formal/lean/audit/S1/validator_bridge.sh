#!/bin/sh
# Keep the compiled Rust validator independent of the Lean graph probes.
set -eu
set -f
export LC_ALL=C
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
root=$(CDPATH='' cd -- "$here/../../../.." && pwd -P)
usage() { echo 'usage: validator_bridge.sh --checked CALL_OBLIGATIONS --work NEW'; }
fail() { echo "$*" >&2; exit 1; }
checked='' work=''
while [ "$#" -gt 0 ]; do
    case "$1" in --help|-h) usage; exit 0 ;; esac
    [ "$#" -ge 2 ] || { usage >&2; exit 2; }
    case "$1" in
        --checked) checked=$2 ;;
        --work) work=$2 ;;
        *) usage >&2; exit 2 ;;
    esac
    shift 2
done
[ -n "$work" ] && [ -n "$checked" ] || { usage >&2; exit 2; }
checked=$(CDPATH='' cd -- "$checked" && pwd -P)
parent=$(CDPATH='' cd -- "$(dirname "$work")" && pwd -P)
case "$parent" in "$root/crates"|"$root/crates/"*) fail 'work inside Rust sources' ;; esac
mkdir -- "$work"
work=$(CDPATH='' cd -- "$work" && pwd -P)
build() { sh "$here/service_build.sh" "$1" "$work/tools"; }
package=${S1_PACKAGE:-$(build s1_package)}
comparison=${S1_COMPARISON:-$(build s1_comparison)}
driver=${S1_VALIDATOR:-$(build s1_validator)}
printf '%s\n' ValidatorBridgeEdges ValidatorBridgeSpecProbe ValidatorBridgeLinearityProbe ValidatorBridgeCopyProbe >"$work/probes"
"$package" collect "$work/probes" "$here" "$work" >"$work/modules"
while read -r module rel; do
    if grep -Fqx "$module" "$work/probes"; then continue; fi
    cmp "$work/$rel" "$checked/$rel" || fail "changed checked parent $rel"
    obj=${rel%.lean}.olean
    [ -f "$checked/$obj" ] || fail "missing parent object $rel"
    ln -s "$checked/$obj" "$work/$obj"
done <"$work/modules"
"$comparison" packages windows-release >"$work/packages"
names=$(cat "$work/packages")
set --
for name in $names; do
    cp "$checked/$name.json" "$work/$name.json"
    set -- "$@" "$work/$name.json"
done
probe() (
    cd "$work"
    export LEAN_PATH="$work" LEAN_NUM_THREADS=1
    lean -j1 -s131072 -M6800 -DwarningAsError=true --run "$@" 2>&1
)
probe ValidatorBridgeEdges.lean "$@" >"$work/edges.txt"
probe ValidatorBridgeSpecProbe.lean --edges "$@" >"$work/declarations.txt"
probe ValidatorBridgeLinearityProbe.lean --rows "$@" >>"$work/declarations.txt"
probe ValidatorBridgeCopyProbe.lean --rows "$@" >>"$work/declarations.txt"
"$driver" rows "$work" "$work/packages" "$work/edges.txt" "$work/declarations.txt" >"$work/rows"

"$driver" sources "$root" >"$work/rust-inputs"
src=$work/source
mkdir "$src"
cp "$root/Cargo.toml" "$root/Cargo.lock" "$src/"
tar -cf "$work/crates.tar" --exclude .git --exclude target -C "$root" crates
tar -xf "$work/crates.tar" -C "$src"
rm "$work/crates.tar"
examples=$src/crates/makoto-validate/examples
mkdir -p "$examples"
example=$examples/validator_bridge.rs
[ ! -e "$example" ] || fail 'unexpected Rust example'
cp "$here/validator_bridge.rs" "$work/original.rs"
cp "$work/original.rs" "$example"
(
    cd "$src"
    CARGO_TARGET_DIR="$work/target" cargo build --locked --offline -j2 -p makoto-validate --example validator_bridge
)
cmp "$here/validator_bridge.rs" "$work/original.rs"
cmp "$work/original.rs" "$example"
binary=$work/target/debug/examples/validator_bridge
if [ -x "$binary.exe" ]; then binary=$binary.exe; fi
"$binary" "$@" <"$work/rows" >"$work/result" 2>"$work/error" || { cat "$work/error" >&2; exit 1; }
[ ! -s "$work/error" ] || fail 'unexpected validator diagnostics'
cmp "$root/formal/native/s1_validator/expected.txt" "$work/result"
cat "$work/result"
i=0
while [ "$i" -lt 14 ]; do
    "$driver" control "$work/rows" "$i" >"$work/packet"
    name=$(head -n 1 "$work/packet")
    sed -n '2p' "$work/packet" >"$work/expected"
    tail -n +3 "$work/packet" >"$work/edited"
    status=0
    "$binary" "$work/$name.json" <"$work/edited" >"$work/observed" 2>"$work/error" || status=$?
    if [ "$status" != 2 ] || [ -s "$work/observed" ] || ! cmp "$work/expected" "$work/error"; then
        fail "did not detect changed row $(cat "$work/expected")"
    fi
    i=$((i+1))
done
for dir in "$src" "$root"; do
    "$driver" sources "$dir" >"$work/current-inputs"
    cmp "$work/rust-inputs" "$work/current-inputs" || fail 'changed Rust validator'
done
cmp "$here/validator_bridge.rs" "$work/original.rs"
cmp "$work/original.rs" "$example"
mkdir "$work/after"
"$package" collect "$work/probes" "$here" "$work/after" >"$work/after/modules"
cmp "$work/modules" "$work/after/modules"
while read -r module rel; do
    cmp "$work/after/$rel" "$work/$rel" || fail "changed source $rel"
    if grep -Fqx "$module" "$work/probes"; then continue; fi
    cmp "$work/$rel" "$checked/$rel" || fail "changed dependency $rel"
done <"$work/modules"
for file in "$@"; do cmp "$file" "$checked/${file##*/}"; done
echo 'Rejected six changed edges and eight changed type verdicts at their exact positions.'
