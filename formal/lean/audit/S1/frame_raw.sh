#!/usr/bin/env bash
# Compare source-value execution with the typed frame driver and instantiate
# both on the program whose canonical Core the Rust checker requires.
set -euo pipefail
set -f
s1=$(cd "$(dirname "$0")" && pwd -P)
root=$(cd "$s1/../../../.." && pwd -P)
here=$root/formal/lean/audit/NativeProof
pkg=$root/formal/native/s1_package
kernel=$root/crates/kamotsu/src/native_proof/kernel.rs
usage() {
    echo "usage: $0 --work NEW [--jobs 1..4] [--scalar] [--checked TRUSTED_OBJECTS]... [--runner AUDIT_EXE]"
    echo "Use --scalar to include the scalar batch proof. Omit --checked for a fresh run."
}
fail() { echo "$*" >&2; exit 2; }
work='' runner='' jobs=2 scalar=''
checked=()
while (( $# )); do
    case "$1" in -h|--help) usage; exit 0 ;; esac
    if [[ $1 == --scalar ]]; then scalar=yes; shift; continue; fi
    [[ $# -gt 1 && -n $2 ]] || fail "missing value for $1"
    case "$1" in
        --work) work=$2 ;;
        --checked) checked+=("$(cd "$2" && pwd -P)") ;;
        --jobs) jobs=$2 ;;
        --runner) runner=$2 ;;
        *) fail "unexpected option $1" ;;
    esac
    shift 2
done
[[ $work ]] || fail '--work is required'
[[ $jobs == [1-4] ]] || fail '--jobs must be between 1 and 4'
mkdir -- "$work"
work=$(cd "$work" && pwd -P)
tree=$work/lean
logs=$work/logs
mkdir "$tree" "$logs"
job=$(mktemp -d "${TMPDIR:-/tmp}/frame-raw.XXXXXXXX")
job=$(cd "$job" && pwd -P)
trap 'rm -r "$job"' EXIT
trap 'exit 1' INT TERM HUP
if [[ -z ${S1_PACKAGE:-} ]]; then S1_PACKAGE=$(sh "$s1/service_build.sh" s1_package "$job"); fi
source "$here/core_decoder/build.sh"
if [[ -z ${KERNEL_MODEL:-} ]]; then
    build_kernel_tool kernel_model
    KERNEL_MODEL=$work/kernel_model/target/debug/kernel_model
fi
select_runner

collect() {
    local dest=$1
    mkdir "$dest"
    cp "$kernel" "$dest/kernel.rs"
    cp "$s1/frame_raw_records.lean.inc" "$dest/FrameRawRecords.lean"
    if [[ $scalar ]]; then
        cp "$s1/frame_raw_scalar.lean.inc" "$dest/FrameRawScalar.lean"
        echo 'import FrameRawScalar' > "$dest/check.lean"
    fi
    cat "$s1/frame_raw.lean.inc" >> "$dest/check.lean"
    cp "$s1/frame_raw_trials.lean.inc" "$dest/trials.lean"
    cp "$s1/frame_raw_header.lean.inc" "$dest/header"
    cp "$s1/frame_raw_kernel.lean.inc" "$dest/tail"
    "$runner" --core > "$dest/frame"
    "$KERNEL_MODEL" pinned "$dest/frame" "$dest/kernel.rs" "$dest/header" "$dest"
    cat "$dest/Matched.lean" "$dest/tail" > "$dest/FrameRawPinned.lean"
}
collect "$logs/core"
cp "$logs/core/check.lean" "$logs/check.lean"
printf '%s\n' FrameRawCases FrameRawObserved > "$logs/roots"
if [[ $scalar ]]; then echo ScalarHostMatrices >> "$logs/roots"; fi
"$S1_PACKAGE" layers "$logs/roots" "$s1" "$tree" > "$logs/all"
cp "$logs/core/FrameRawPinned.lean" "$logs/core/FrameRawRecords.lean" "$tree/"
if [[ $scalar ]]; then cp "$logs/core/FrameRawScalar.lean" "$tree/"; fi
: > "$logs/layers"
: > "$logs/parents"
while IFS= read -r level; do
    layer=''
    for module in $level; do
        if [[ $module != FrameRaw* && $module != audit.NativeProof.RuntimeOperators &&
              $module != audit.NativeProof.RuntimeRaw && ${#checked[@]} -gt 0 ]]; then
            echo "$module" >> "$logs/parents"
        else
            layer="$layer $module"
        fi
    done
    if [[ $layer ]]; then echo "${layer# }" >> "$logs/layers"; fi
done < "$logs/all"
printf '%s\n' FrameRawPinned FrameRawRecords >> "$logs/layers"
if [[ $scalar ]]; then echo FrameRawScalar >> "$logs/layers"; fi
if (( ${#checked[@]} )); then
    bash "$pkg/reuse.sh" "$tree" "$logs/parents" "${checked[@]}"
    echo "Trusting $(wc -l < "$logs/parents") checked prerequisites with matching sources."
fi
sh "$pkg/replay.sh" "$tree" "$logs" "$jobs"
LEAN_PATH="$tree" lean -j1 -s131072 -M2700 -DwarningAsError=true --run "$logs/core/trials.lean" > "$logs/pairs"
awk 'NR % 2' "$logs/pairs" > "$logs/requests"
awk '!(NR % 2)' "$logs/pairs" > "$logs/expected"
"$runner" < "$logs/requests" > "$logs/observed"
[[ $(wc -l < "$logs/requests") -eq 12 && $(wc -l < "$logs/expected") -eq 12 ]]
cmp "$logs/expected" "$logs/observed"
# Re-read all proof inputs and reject any source movement.
collect "$job/core"
diff -r "$logs/core" "$job/core"
mkdir "$job/after"
"$S1_PACKAGE" layers "$logs/roots" "$s1" "$job/after" > "$logs/after"
cmp "$logs/all" "$logs/after"
while IFS= read -r level; do
    for module in $level; do
        file=${module//.//}.lean
        cmp "$tree/$file" "$job/after/$file"
    done
done < "$logs/all"
cat "$logs/audit"
echo 'Pinned all four kernel functions. Proved and matched twelve Rust verdicts and statement counts.'
