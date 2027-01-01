#!/usr/bin/env bash
# Keep the producer, C measurements and Lean checker independent of the
# Makoto program that selects elements and assembles the dependency graph.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
proof=$(dirname "$here")
root=$(cd "$proof/../../../.." && pwd -P)
usage() {
    echo "usage: $0 --store DIR [--export DIR] [--models DIR]"
}
invalid() { usage >&2; exit 2; }
store=
output=
models=
while (( $# )); do
    case $1 in
        --store) [[ $# -ge 2 && ! $store && -d $2 ]] || invalid
            store=$(cd "$2" && pwd -P); shift 2 ;;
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
# The changed copy takes the width of an atomic cell from its payload type
# without the table entry of a refinement.
if [[ -z ${LAYOUT_OBSERVER:-} ]]; then
    production_change "$root/toolchain/interp/int_builtin.mkt" \
        'let mut e = innermost(&p,&mut m,at);' \
        'let mut e = if around.len() == 1 && tag(&p,around[0]) == TY_ATOMIC { scalar((int_bits(payload(&p,at))/8) as u64) } else { innermost(&p,&mut m,at) };' > "$work/width_alone.mkt"
    production_observer layouts LAYOUT_OBSERVER "width_alone=$work/width_alone"
fi
cd "$work"
export LEAN_PATH="$work:${LEAN_PATH:?run from lake env}"
if [[ -z $models ]]; then
    mkdir -p audit/NativeProof
    cp "$proof/AxiomCheck.lean" audit/NativeProof/
    lean -DwarningAsError=true -o audit/NativeProof/AxiomCheck.olean audit/NativeProof/AxiomCheck.lean
fi
for m in ByteReserve WideReserve LayoutArithmetic ElementLayout LayoutTable LayoutCache; do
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
# The interpreter's table of named layouts, and an atomic cell with a refined
# payload in the emitted C.
sed 's/^struct Empty {}$/enum Empty { A, B }/' "$here/types.mkt" > other.mkt
for name in types other atomic; do
    source_file="$here/$name.mkt"
    if [[ $name == other ]]; then source_file=other.mkt; fi
    production_package "$work/$name" "layout_$name"
    printf '\n[capabilities]\nalloc = true\n' >> "$name/Kamotsu.toml"
    cp "$source_file" "$name/src/main.mkt"
    "$MAKOTOC" emit-core --std "$root/std" "$name" > emitted
    printf %s "$(cat emitted)" > "$name.json"
done
for name in types other; do
    production_change "$name.json" '"base":{"Int":"I16"}' '"base":{"Box":{"Int":"I16"}}' > changed.json
    # Canonical Core has no newline at its end.
    printf %s "$(cat changed.json)" > "$name.json"
done
"$LAYOUT_OBSERVER" --table store.json types.json other.json
"$CORE_EMIT_C" atomic.json > atomic.c
cells=$(sed -n 's/.*mk_vec_grow(.*, sizeof(\(mk_atomic_[a-z0-9_]*\)), _Alignof(\(mk_atomic_[a-z0-9_]*\)), &ok).*/\1 \2/p' atomic.c)
[[ $cells == $'mk_atomic_uint32_t mk_atomic_uint32_t\nmk_atomic_uint32_t mk_atomic_uint32_t' ]] || exit 1
{
    printf '#define main program_main\n#include "atomic.c"\n#undef main\n'
    printf 'int main(void) { return !(sizeof(mk_atomic_uint32_t) == 4 && _Alignof(mk_atomic_uint32_t) == 4); }\n'
} > cell.c
cc -std=c11 -O1 cell.c -o cell
./cell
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
