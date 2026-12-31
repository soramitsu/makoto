#!/usr/bin/env bash
# Match the runtime sources, then check the projected driver, its
# evaluator simulation and the local obligations on a Rust projection.
set -euo pipefail
set -f
here=$(cd "$(dirname "$0")" && pwd -P)
root=$(cd "$here/../../../.." && pwd -P)
pkg=$root/formal/native/s1_package
usage() {
    echo "usage: $0 --work NEW [--jobs 1..4] [--checked TRUSTED_OBJECTS] [--events]"
    echo 'Use the project/formal/lean/.lake/build/lib/lean tree from frame_replay.sh,'
    echo 'or omit --checked to rebuild the complete dependency closure.'
    echo "Use --events to run the production interpreter on the checked loop and call controls."
}
fail() { echo "$*" >&2; exit 2; }
work='' checked='' jobs=2 events=
while (( $# )); do
    if [[ $1 == --events ]]; then events=1; shift; continue; fi
    case "$1" in -h|--help) usage; exit 0 ;; esac
    [[ $# -gt 1 && -n $2 ]] || fail "missing value for $1"
    case "$1" in
        --work) work=$2 ;;
        --checked) checked=$2 ;;
        --jobs) jobs=$2 ;;
        *) fail "unexpected option $1" ;;
    esac
    shift 2
done
[[ $work ]] || fail '--work is required'
[[ $jobs == [1-4] ]] || fail '--jobs must be between 1 and 4'
if [[ $checked ]]; then checked=$(cd "$checked" && pwd -P); fi
mkdir -- "$work"
work=$(cd "$work" && pwd -P)
tree=$work/lean
logs=$work/logs
snapshot=$work/source
mkdir "$tree" "$logs" "$snapshot"
job=$(mktemp -d "${TMPDIR:-/tmp}/frame-simulation.XXXXXXXX")
job=$(cd "$job" && pwd -P)
trap 'rm -r "$job"' EXIT
trap 'exit 1' INT TERM HUP
if [[ -z ${S1_PACKAGE:-} ]]; then S1_PACKAGE=$(sh "$here/service_build.sh" s1_package "$job"); fi
build() {
    local source=$1 package=$2
    mkdir "$job/$package"
    cp -R "$source/$package"/{Kamotsu.toml,src} "$job/$package/"
    "${KAMOTSU:-kamotsu}" --package "$job/$package" build >&2
    echo "$job/$package/target/debug/$package"
}
if [[ -z ${FRAME_REPLAY:-} ]]; then FRAME_REPLAY=$(build "$here" frame_replay); fi
"$FRAME_REPLAY" capture "$root" "$snapshot" > "$logs/inputs"
folder=$snapshot/formal/lean/audit/NativeProof
# Each projection reads the same frozen interpreter and runtime packages.
for name in arithmetic frames rvalues refinement; do
    variable=RUNTIME_$(echo "$name" | tr '[:lower:]' '[:upper:]')
    if [[ -z ${!variable:-} ]]; then
        reader=$(build "$folder" "runtime_$name")
        export "$variable=$reader"
    fi
done
for name in arithmetic frames rvalues entry refinement; do
    script=runtime_$name.sh
    bash "$folder/$script" > "$logs/$script.txt" 2>&1 || { cat "$logs/$script.txt" >&2; exit 1; }
    cat "$logs/$script.txt"
done

printf '%s\n' FrameSlotControls FrameSlotRelation FrameHeapControls FrameEventControls > "$logs/roots"
"$S1_PACKAGE" layers "$logs/roots" "$here" "$tree" > "$logs/all"
cp "$here/frame_simulation.lean.inc" "$logs/check.lean"
cp "$here/frame_slots.sh" "$here/frame_slots.rs.in" "$logs/"
if [[ $events ]]; then
    cp "$here/frame_events.sh" "$logs/"
    cp -R "$here/observers" "$logs/observers"
fi
: > "$logs/layers"
: > "$logs/parents"
while IFS= read -r level; do
    layer=''
    for module in $level; do
        case "$module" in
            audit.NativeProof.*)
                file=${module//.//}.lean
                cmp "$tree/$file" "$snapshot/formal/lean/$file"
                if [[ $checked ]]; then
                    echo "$module" >> "$logs/parents"
                    continue
                fi ;;
            Frame*) ;;
            *) fail "unexpected module $module" ;;
        esac
        layer="$layer $module"
    done
    if [[ $layer ]]; then echo "${layer# }" >> "$logs/layers"; fi
done < "$logs/all"
if [[ $checked ]]; then
    bash "$pkg/reuse.sh" "$tree" "$logs/parents" "$checked"
    echo 'Trusting checked runtime objects with matching regenerated sources.'
fi
sh "$pkg/replay.sh" "$tree" "$logs" "$jobs"
bash "$logs/frame_slots.sh" "$snapshot" "$logs/frame_slots.rs.in" "$tree" "$work/slots"
cmp "$here/frame_slots.sh" "$logs/frame_slots.sh"
cmp "$here/frame_slots.rs.in" "$logs/frame_slots.rs.in"
if [[ $events ]]; then
    bash "$logs/frame_events.sh" "$root" "$logs/observers" "$tree" "$work/events"
    cmp "$here/frame_events.sh" "$logs/frame_events.sh"
    diff -r "$here/observers" "$logs/observers"
fi
"$FRAME_REPLAY" inputs "$root" > "$logs/after"
cmp "$logs/inputs" "$logs/after"
"$FRAME_REPLAY" inputs "$snapshot" > "$logs/frozen"
cmp "$logs/inputs" "$logs/frozen"
cmp "$here/frame_simulation.lean.inc" "$logs/check.lean"
while IFS= read -r level; do
    for module in $level; do
        case "$module" in
            audit.NativeProof.*)
                file=${module//.//}.lean
                cmp "$tree/$file" "$snapshot/formal/lean/$file" ;;
            Frame*) cmp "$tree/$module.lean" "$here/$module.lean" ;;
        esac
    done
done < "$logs/all"
cat "$logs/audit"
echo "Verified both nine-tick results, four false claims, both limits and six mutable-slot checks."
echo "Replayed 15 driver iterations for each verdict and checked fuel, block cursors and sparse writeback."
echo "Proved the iteration bound of five times the tick limit plus one for every typed entry."
