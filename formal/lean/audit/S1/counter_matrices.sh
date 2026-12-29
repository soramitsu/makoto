#!/usr/bin/env bash
# Build the independent matrix derivation. Lean receives only the staged
# source files and the three per-package JSON projections.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
root=$(cd "$here/../../../.." && pwd -P)
plan=$here/counter_matrices.json
usage() {
    echo "Usage: bash counter_matrices.sh [--services DIR] [--generated DIR]"
    echo "  (--archive DIR | --checked DIR [--lean-bin DIR] --out NEW_DIR)"
}
bad() { usage >&2; exit 2; }
services=$root/target/services-02 generated='' checked='' lean_bin='' archive='' out=''
sources_only=false audit=''
while (( $# )); do
    case "$1" in
        -h|--help) usage; exit 0 ;;
        --sources) sources_only=true; shift; continue ;;
    esac
    [[ $# -ge 2 && $2 && $2 != --* ]] || bad
    case "$1" in
        --services) services=$2 ;;
        --audit) audit=$2 ;;
        --generated) generated=$2 ;;
        --checked) checked=$2 ;;
        --lean-bin) lean_bin=$2 ;;
        --archive) archive=$2 ;;
        --out) out=$2 ;;
        *) bad ;;
    esac
    shift 2
done
if $sources_only; then
    [[ ! $archive && ! $out ]] || bad
    [[ ! $audit || ( ! -e $audit && ! -L $audit ) ]] || bad
else
    [[ ! $audit ]] || bad
    [[ ( $archive && ! $out ) || ( $out && ! $archive ) ]] || bad
    services=$(cd "$services" && pwd -P)
    generated=${generated:-$services/qualification-closure-20261222/core-goals/generated}
    generated=$(cd "$generated" && pwd -P)
    if [[ $archive ]]; then
        [[ -f $archive/report.json ]] || { echo 'Missing matrix report' >&2; exit 1; }
    else
        [[ ! -e $out && ! -L $out ]] || { echo 'Output directory already exists' >&2; exit 1; }
        [[ $checked ]] || { echo 'Supply --checked from a fresh goal replay' >&2; exit 1; }
        checked=$(cd "$checked" && pwd -P)
    fi
fi

work=$(mktemp -d "${TMPDIR:-/tmp}/counter-matrices.XXXXXXXX")
work=$(cd "$work" && pwd -P)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
build() { sh "$here/service_build.sh" "$1" "$work/build-$1"; }
driver=${S1_COUNTER_MATRIX:-$(build s1_counter_matrix)}
calls=${S1_CALLS:-$(build s1_calls)}
modules=(CounterMatrices CounterMatrixSource CounterMatrixPacket)
printf '%s' CounterMatrixPacket >"$work/roots"
printf '%s' "${modules[*]}" >"$work/modules"
printf 'Makoto.S1.Counter.Matrices.%s\n' evaluated serialized sound receipt selected prepared \
    Source.checked Packet.concludes Packet.sound >"$work/targets"

sources() {
    local dir=$1 mod file rel
    mkdir "$dir"
    for mod in "${modules[@]}"; do cp "$here/$mod.lean" "$here/${mod}VM.lean" "$dir/"; done
    "$calls" theorems "$work/roots" "$work/modules" "$work/targets" >"$dir/audit"
    # Historical producer identities are inputs only. No Python runs.
    for file in counter_matrices.py counter_matrix_syntax.py counter_matrix_check.py; do
        rel=formal/lean/audit/S1/$file
        if [[ ${S1_HISTORICAL_SOURCE:-} ]]; then
            [[ -f $S1_HISTORICAL_SOURCE/$rel && ! -L $S1_HISTORICAL_SOURCE/$rel ]] || return 1
            cp "$S1_HISTORICAL_SOURCE/$rel" "$dir/$file"
        else
            git -C "$root" --no-replace-objects show \
                "75826d8bebaf4d58fb26e4975809433e58be82864cdcf63fac33b1cf3953cb5f:$rel" >"$dir/$file"
        fi
    done
}
sources "$work/first"
if $sources_only; then
    "$driver" sources "$plan" "$work/first"
    if [[ $audit ]]; then (set -C; cat "$work/first/audit" >"$audit"); fi
    exit 0
fi

stage() {
    local dir=$1
    mkdir "$dir/data" "$dir/data/combined" "$dir/data/nested" "$dir/data/release"
    "$driver" stage "$plan" "$dir" "$services" "$generated" "$dir/data" >"$dir/projection"
}
stage "$work/first"
if [[ $archive ]]; then
    "$driver" archive "$plan" "$work/first/projection" "$archive"
    exit 0
fi

"$driver" parents "$plan" "$services" "$checked" >"$work/objects"
while IFS= read -r file; do
    [[ -f $checked/$file ]] || { echo "Missing checked parent $file" >&2; exit 1; }
done <"$work/objects"
if [[ $lean_bin ]]; then lean=$(cd "$lean_bin" && pwd -P)/lean; else lean=$(command -v lean); fi
tree=$work/first/data
logs=$work/logs
mkdir "$logs"
execute() (
    local name=$1
    shift
    cd "$tree"
    export LEAN_PATH="$tree:$checked" LEAN_NUM_THREADS=1
    if [[ $1 == --run ]]; then ulimit -s "$(ulimit -H -s)"; fi
    "$lean" -j1 -s131072 -M6500 -DwarningAsError=true "$@" >"$logs/$name" 2>&1 ||
        { tail -c 2048 "$logs/$name" >&2; exit 1; }
)
for mod in "${modules[@]}"; do
    cp "$work/first/$mod.lean" "$work/first/${mod}VM.lean" "$tree/"
    execute "$mod" -o "$mod.olean" "$mod.lean"
done
execute audit --stdin <"$work/first/audit"
cat "$logs/audit"
dispatch=$services/qualification-dispatch-20261221/s1
prelude=$services/qualification-sail-20261221/s1/mixed/Count/Prelude.lean
vm() { local file=$1; shift; execute "$file" --run "$file" "$@"; cat "$logs/$file"; }
vm CounterMatricesVM.lean "$tree/combined" "$tree/nested" "$tree/release"
vm CounterMatrixSourceVM.lean "$tree" "$dispatch"
vm CounterMatrixPacketVM.lean "$prelude" "$tree" "$dispatch/combined" "$dispatch/nested" "$dispatch/canonical/release"

sources "$work/last"
stage "$work/last"
cmp "$work/first/projection" "$work/last/projection"
"$driver" report "$plan" "$work/last/projection" "$logs" >"$work/last/data/report.json"
mkdir -p "$(dirname "$out")"
mkdir "$out"
cp -R "$work/last/data/." "$out/"
"$driver" summary "$plan" "$work/last/projection"
