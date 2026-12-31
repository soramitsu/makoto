#!/usr/bin/env bash
# Keep the producer, C measurements and Lean checker independent of the
# Makoto program that selects elements and assembles the dependency graph.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
proof=$(dirname "$here")
root=$(cd "$proof/../../../.." && pwd -P)
usage() {
    echo "usage: $0 --store DIR [--release] [--export DIR] [--models DIR]"
}
invalid() { usage >&2; exit 2; }
store=
output=
models=
release=0
cargo_args=(build --locked --offline --message-format=json -p makoto-front -p ukehi -p makoto-interp -p makoto-cgen)
while (( $# )); do
    case $1 in
        --store) [[ $# -ge 2 && ! $store && -d $2 ]] || invalid
            store=$(cd "$2" && pwd -P); shift 2 ;;
        --release) [[ $release == 0 ]] || invalid
            release=1; cargo_args+=(--release); shift ;;
        --models) [[ $# -ge 2 && ! $models && -d $2 ]] || invalid
            models=$(cd "$2" && pwd -P); shift 2 ;;
        --export) [[ $# -ge 2 && ! $output && $2 && ! -e $2 && ! -L $2 ]] || invalid
            case $2 in /*) output=$2 ;; *) output="$PWD/$2" ;; esac
            shift 2 ;;
        --help|-h) usage; exit 0 ;;
        *) invalid ;;
    esac
done
[[ $store && -f $store/core.json && -f $store/process.c ]] || invalid
work=$(mktemp -d "${TMPDIR:-/tmp}/layout-cases.XXXXXXXX")
work=$(cd "$work" && pwd -P)
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
cp "$store/core.json" "$work/store.json"
cp "$store/process.c" "$here"/Observed*.lean.in "$work/"
if [[ -z ${LAYOUT_CASES:-} ]]; then
    mkdir "$work/tool"
    cp -R "$here/Kamotsu.toml" "$here/src" "$work/tool/"
    "${KAMOTSU:-kamotsu}" --package "$work/tool" build >&2
    LAYOUT_CASES="$work/tool/target/debug/layout_cases"
fi
bash "$proof/reserve_audit/check.sh" layout
. "$proof/production/tools.sh"
production_makotoc
production_emitter
production_observer layouts LAYOUT_OBSERVER
if [[ -z ${LAYOUT_CACHE:-} ]]; then
    # Inspect the private layout cache in a disposable copy of the Rust
    # interpreter's implementation, which the Lean model of it describes.
    (cd "$root" && cargo "${cargo_args[@]}") > "$work/artifacts"
    {
        cat "$root/crates/makoto-interp/src/layout.rs"
        printf '\n'
        cat "$proof/layout_cache.rs"
    } > "$work/cache.rs"
    sh "$proof/interpreter_driver.sh" --linked "$work/artifacts" "$work/cache.rs" "$work/cache"
    LAYOUT_CACHE="$work/cache"
fi
cd "$work"
export LEAN_PATH="$work:${LEAN_PATH:?run from lake env}"
if [[ -z $models ]]; then
    mkdir -p audit/NativeProof
    cp "$proof/AxiomCheck.lean" audit/NativeProof/
    lean -DwarningAsError=true -o audit/NativeProof/AxiomCheck.olean audit/NativeProof/AxiomCheck.lean
fi
for m in ByteReserve WideReserve LayoutArithmetic ElementLayout LayoutCache; do
    base=audit/NativeProof/$m
    if [[ $models ]]; then
        cmp "$proof/$m.lean" "$models/$base.lean"
        test -f "$models/$base.olean"
    else
        cp "$proof/$m.lean" "$base.lean"
        lean -DautoImplicit=false -DwarningAsError=true -o "$base.olean" "$base.lean"
        leanchecker "audit.NativeProof.$m"
    fi
done
if [[ $models ]]; then export LEAN_PATH="$work:$models:$LEAN_PATH"; fi
"$LAYOUT_CACHE" store.json
"$LAYOUT_CASES" corpus > main.mkt
production_package "$work/layouts" layouts
printf '\n[capabilities]\nalloc = true\nio = true\n' >> "$work/layouts/Kamotsu.toml"
cp main.mkt layouts/src/
"$MAKOTOC" emit-core --std "$root/std" layouts > emitted
printf %s "$(cat emitted)" > core.json
"$CORE_EMIT_C" core.json > checked.c
"$CORE_EMIT_C" core.json --release > release.c
# The C must be the emission of the Core whose types are measured.
"$CORE_EMIT_C" store.json --release | cmp - process.c
"$LAYOUT_CASES" prepare
"$LAYOUT_OBSERVER" store.json store.elements > store.sizes
"$LAYOUT_OBSERVER" core.json generated.elements > generated.sizes
for i in 0 1 2 3 4 5 6 7; do
    if (( i >= 3 )); then cp "changed$i.c" changed.c; fi
    cc -std=c11 -O1 "probe$i.c" -o measure
    ./measure > "measured$i.txt"
done
"$LAYOUT_CASES" replay
lean -DwarningAsError=true -DautoImplicit=false -o ObservedLayouts.olean ObservedLayouts.lean
leanchecker ObservedLayouts
if [[ $output ]]; then
    mkdir "$output"
    cp ObservedLayouts.lean main.mkt core.json checked.c release.c layouts.json "$output/"
fi
echo "Lean and leanchecker matched 160 element types in checked and release C, 14 store declarations and both reservation specializations at six sites."
