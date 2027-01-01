#!/usr/bin/env bash
# Compare source-value execution with the typed frame driver and instantiate
# both on the program whose canonical Core the checker requires.
set -euo pipefail
set -f
s1=$(cd "$(dirname "$0")" && pwd -P)
root=$(cd "$s1/../../../.." && pwd -P)
here=$root/formal/lean/audit/NativeProof
pkg=$root/formal/native/s1_package
kernel=$root/toolchain/nativeproof/np_audited.mkt
usage() {
    echo "usage: $0 --work NEW [--jobs 1..4] [--scalar] [--passes] [--checked TRUSTED_OBJECTS]... [--runner AUDIT_EXE]"
    echo "          [--release entry|structured PRELUDE CORE OFUDA EVIDENCE_DIR]"
    echo "Use --passes to compare the slot functions and every pre-pass frame state of the interpreter with the model."
    echo "Use --release for the scalar proof plus a comparison on the supplied package."
    echo "Use --scalar to check scalar batches and complete package execution. Omit --checked for a fresh run."
}
fail() { echo "$*" >&2; exit 2; }
work='' runner='' jobs=2 scalar='' route='' passes=''
checked=()
while (( $# )); do
    case "$1" in -h|--help) usage; exit 0 ;; esac
    if [[ $1 == --passes ]]; then passes=yes; shift; continue; fi
    if [[ $1 == --scalar ]]; then scalar=yes; shift; continue; fi
    if [[ $1 == --release ]]; then
        [[ $# -ge 6 && ( $2 == entry || $2 == structured ) ]] || fail "invalid --release arguments"
        scalar=yes route=$2 prelude=$3 core=$4 ofuda=$5 evidence=$6
        [[ -f $prelude && -f $core && -f $ofuda && -d $evidence ]] || fail "missing package input"
        shift 6
        continue
    fi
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
    cp "$kernel" "$dest/np_audited.mkt"
    cp "$s1/frame_raw_records.lean.inc" "$dest/FrameRawRecords.lean"
    cp "$s1/frame_raw_events.lean.inc" "$dest/FrameRawEventTrials.lean"
    if [[ $passes ]]; then cp "$s1"/frame_{passes,slots}.sh "$s1/frame_passes.lean.inc" "$dest/"; cp -R "$s1/observers" "$dest/observers"; fi
    cp "$s1/frame_flat_pinned.lean.inc" "$dest/FrameFlatPinned.lean"
    if [[ $scalar ]]; then
        cp "$s1/frame_raw_scalar.lean.inc" "$dest/FrameRawScalar.lean"
        cp "$s1/frame_raw_release.lean.inc" "$dest/FrameRawRelease.lean"
        printf '%s\n' 'import FrameRawScalar' 'import FrameRawRelease' > "$dest/check.lean"
    fi
    if [[ $route ]]; then
        mkdir "$dest/release"
        cp "$s1/frame_raw_compare.lean.inc" "$dest/compare.lean"
        cp "$prelude" "$dest/release/prelude"
        cp "$core" "$dest/release/core"
        cp "$ofuda" "$dest/release/ofuda"
        cp -R "$evidence/." "$dest/release/evidence"
    fi
    cat "$s1/frame_raw.lean.inc" >> "$dest/check.lean"
    cp "$s1/frame_raw_trials.lean.inc" "$dest/trials.lean"
    cp "$s1/frame_raw_header.lean.inc" "$dest/header"
    cp "$s1/frame_raw_kernel.lean.inc" "$dest/tail"
    "$runner" --core > "$dest/frame"
    "$KERNEL_MODEL" pinned "$dest/frame" "$dest/np_audited.mkt" "$dest/header" "$dest"
    cat "$dest/Matched.lean" "$dest/tail" > "$dest/FrameRawPinned.lean"
}
collect "$logs/core"
cp "$logs/core/check.lean" "$logs/check.lean"
printf '%s\n' FrameRawCases FrameRawObserved FrameRawProjection FrameVectorReadAliases FrameVectorReadReplay FrameFlatReplay FrameFlatControls > "$logs/roots"
if [[ $scalar ]]; then echo FrameRawPackage >> "$logs/roots"; fi
"$S1_PACKAGE" layers "$logs/roots" "$s1" "$tree" > "$logs/all"
cp "$logs/core/FrameRawPinned.lean" "$logs/core/FrameRawRecords.lean" "$logs/core/FrameRawEventTrials.lean" "$logs/core/FrameFlatPinned.lean" "$tree/"
if [[ $scalar ]]; then cp "$logs/core/FrameRawScalar.lean" "$logs/core/FrameRawRelease.lean" "$tree/"; fi
: > "$logs/layers"
: > "$logs/parents"
while IFS= read -r level; do
    layer=''
    for module in $level; do
        if [[ $module != FrameRaw* && $module != FrameVector* && $module != FrameFlat* && $module != audit.NativeProof.RuntimeOperators &&
              $module != audit.NativeProof.RuntimeRaw && ${#checked[@]} -gt 0 ]]; then
            echo "$module" >> "$logs/parents"
        else
            layer="$layer $module"
        fi
    done
    if [[ $layer ]]; then echo "${layer# }" >> "$logs/layers"; fi
done < "$logs/all"
printf '%s\n' FrameRawPinned FrameRawRecords FrameRawEventTrials FrameFlatPinned >> "$logs/layers"
if [[ $scalar ]]; then echo 'FrameRawScalar FrameRawRelease' >> "$logs/layers"; fi
if (( ${#checked[@]} )); then
    bash "$pkg/reuse.sh" "$tree" "$logs/parents" "${checked[@]}"
    echo "Trusting $(wc -l < "$logs/parents") checked prerequisites with matching sources."
fi
sh "$pkg/replay.sh" "$tree" "$logs" "$jobs"
LEAN_PATH="$tree" lean -j1 -s131072 -M2700 -DwarningAsError=true --run "$logs/core/trials.lean" > "$logs/pairs"
compare() {
    local dir=$1 count
    awk 'NR % 2' "$dir/pairs" > "$dir/requests"
    awk '!(NR % 2)' "$dir/pairs" > "$dir/expected"
    count=$(wc -l < "$dir/requests")
    [[ $count -gt 0 && $(wc -l < "$dir/expected") -eq $count ]] || fail "requests and expected results do not pair"
    "$runner" < "$dir/requests" > "$dir/observed"
    cmp "$dir/expected" "$dir/observed"
}
compare "$logs"
[[ $(wc -l < "$logs/requests") -eq 12 ]] || fail "expected twelve controls"
if [[ $route ]]; then
    mkdir "$logs/release"
    input=$logs/core/release
    LEAN_PATH="$tree" lean -j1 -s131072 -M6800 -DwarningAsError=true --run "$logs/core/compare.lean" \
        "$route" "$input/prelude" "$input/core" "$input/ofuda" "$input/evidence" > "$logs/release/pairs"
    compare "$logs/release"
fi
if [[ $passes ]]; then
    bash "$logs/core/frame_slots.sh" "$root" "$logs/core/observers" "$tree" "$work/slots"
    [[ -n ${FRAME_SLOTS:-} ]] || export FRAME_SLOTS=$work/slots/actual
    bash "$logs/core/frame_passes.sh" "$root" "$logs/core/observers" "$tree" "$logs" "$work/passes"
fi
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
echo 'Pinned all four kernel functions. Both drivers matched twelve verdicts and statement counts of the interpreter.'
if [[ $route ]]; then
    echo "Matched all $(wc -l < "$logs/release/requests") generated matrix calls for the $route package."
fi
