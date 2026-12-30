#!/bin/sh
# Sourced by step_replay.sh. Record genuine refusals in the order checked
# by the step_controls reader. A successful edit stops the run immediately.
reject() {
    if "$@" >"$work/unexpected" 2>"$work/error"; then
        echo 'accepted a changed input' >&2
        exit 1
    fi
    test ! -s "$work/unexpected"
    jq -Rs 'rtrimstr("\n")' "$work/error" >>"$work/refusals"
}
slices() {
    "$project" sizes "$run" >"$work/sizes" || return 1
    "$entry" slices "$work/sizes" "$run/instructions.bin"
}
runner_history() {
    sh "$here/step_project/runner.sh" history unused "$run" "$work"
}
sh "$here/step_archive/controls.sh" "$archive_reader" "$work"
run="$work/my archive"
target=$run/instructions.bin
printf a >"$target"
"$checks" stimuli >"$work/probes"
cp "$here/vector_continuous.h" "$work/changed"
printf ' ' >>"$work/changed"
: >"$work/runtime"
reject "$checks" instrument "$work/changed" "$here/vector_sail.c" "$here/vector_trace.h" "$work/runtime"
for i in 0 1; do
    jq -jr --argjson i "$i" '.[1][$i]' "$work/probes" >"$work/hook"
    reject "$checks" hook "$work/hook"
done
for i in 0 1 2; do
    set -- --evidence e --output o --lean-bin l --snapshot s --sail-source c
    for key in $(jq -r --argjson i "$i" '.[2][$i][]' "$work/probes"); do set -- "$@" "--$key" x; done
    reject "$project" options "$@"
done
reject runner_history
dd if=/dev/zero of="$work/short" bs=25 count=1 2>/dev/null
reject "$checks" damaged "$work/short"
reject slices
dd if=/dev/zero of="$run/0/pc.bin" bs=4 count=1 2>/dev/null
reject slices
printf '\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377\377' >"$target"
reject slices
dd if=/dev/zero of="$run/0/pc.bin" bs=388 count=1 2>/dev/null
dd if=/dev/zero of="$target" bs=1552 count=1 2>/dev/null
reject slices
jq -c --rawfile data "$work/copy/instructions.bin" --slurpfile errors "$work/refusals" \
    '[length,$data,.["32/out"].sha256,$errors]' "$work/manifest" >"$work/observed"
"$checks" archive "$work/observed"

if [ -n "${MAKOTO_TEST_STEP_RUN:-}" ]; then
    run=$MAKOTO_TEST_STEP_RUN
    target=$run/instructions.bin
    dd if="$target" of="$work/first" bs=8260 count=1 2>/dev/null
    "$entry" buffers "$work/first" >"$work/records"
    "$project" restore "$work/records" >"$work/restored"
    : >"$work/refusals"
    head -c 8259 "$work/first" >"$work/damaged"
    reject "$entry" buffers "$work/damaged"
    cp "$work/first" "$work/damaged"
    printf '\0' >>"$work/damaged"
    reject "$entry" buffers "$work/damaged"
    for i in 0 1 2 3; do
        offset=$(jq -r --argjson i "$i" '.[3][$i][0]' "$work/probes")
        value=$(jq -r --argjson i "$i" '.[3][$i][1]' "$work/probes")
        cp "$work/first" "$work/damaged"
        printf '%b' "\\0$(printf '%03o' "$value")" | dd of="$work/damaged" bs=1 seek="$offset" conv=notrunc 2>/dev/null
        reject "$entry" buffers "$work/damaged"
    done
    slices >"$work/slices"
    "$project" last "$work" "$run" >"$work/positions"
    tail -c "$(cat "$work/last-size")" "$target" >"$work/tail"
    jq -c --slurpfile errors "$work/refusals" --slurpfile at "$work/positions" \
        --slurpfile bytes "$work/piece-bytes" '[length,$errors,$at[0],$bytes[0]]' "$work/records" >"$work/summary"
    "$checks" callers "$work/summary" "$work/first" "$work/restored" "$work/tail" "$work/last"
    if [ -n "${MAKOTO_TEST_STEP_RUNNER:-}" ]; then
        get_boot "$here/../../../target/services-02"
        runner_history >"$work/schedule"
        sh "$here/step_project/runner.sh" mutations "$MAKOTO_TEST_STEP_RUNNER" "$run" "$work"
        echo "Runner rejected $(jq length "$work/controls") damaged prefixes."
    fi
fi
