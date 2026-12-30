#!/bin/sh
# Sourced by retail_seed_audit.sh after the native readers are resolved.
# Keep raw u64 values in Makoto. jq handles only options and diagnostic text.
refusal() {
    if "$@" >"$work/unexpected" 2>"$work/err"; then
        echo 'accepted a changed input' >&2
        exit 1
    fi
    test ! -s "$work/unexpected"
    jq -Rs 'rtrimstr("\n")' "$work/err" >>"$work/refusals"
}

probe_options() {
    jq -r --argjson omit "$1" '.[0][], (.[1] | to_entries[] | select((.key/2|floor) != $omit) | .value)' \
        "$work/probes" >"$work/words"
    set --
    while IFS= read -r word; do set -- "$@" "$word"; done <"$work/words"
    "$reader" options "$@"
}

seed_controls() {
    "$checks" probes >"$work/probes"
    probe_options -1 >"$work/args"
    for n in 0 1 2; do refusal probe_options "$n"; done
    for n in 0 1 2 3 4 5 6 7 8; do
        dir=$work/probe$n
        mkdir "$dir"
        "$reader" probe "$dir" "$work/probes" "$n" >/dev/null
        if [ "$n" = 0 ]; then
            draw prefix "$dir" >"$work/first"
        else
            refusal draw prefix "$dir"
        fi
    done
    mkdir -p "$work/niuepay-vector/chain"
    printf changed >"$work/niuepay-vector/chain/main.rs"
    refusal "$reader" drivers "$work" "$here/seed_project/drivers.json"
    jq -s . "$work/refusals" >"$work/errors"
    "$schedule" seed >"$work/columns"
    "$reader" columns "$work" "$work/columns" >/dev/null
    render
    "$reader" observed-seed "$work" >"$work/summary"
    "$checks" seed ec87aeee718e18a5418a861f9e126703b547b477e0d149909566806a213f78a0 \
        "$work/summary" "$work/raw"
}

waiver_controls() (
    waiver_bin=$(CDPATH='' cd -- "$MAKOTO_TEST_LEAN_BIN" && pwd)
    proof_dir=$(CDPATH='' cd -- "$MAKOTO_TEST_RETAIL_LEAN" && pwd)
    "$checks" waivers >"$work/waivers"
    mkdir "$work/waiver"
    cd "$work/waiver" || exit 1
    export LEAN_PATH="$PWD:$proof_dir" PATH="$waiver_bin:$PATH"
    i=0
    for name in Original WrongCursor WrongCredit; do
        "$reader" case "$work/waivers" "$i" >"$name.lean"
        code=0
        "$waiver_bin/lean" -j1 -s65536 -DwarningAsError=true -o "$name.olean" "$name.lean" >log 2>&1 || code=$?
        jq -Rn --argjson status "$code" --rawfile log log '[$status,($log | rtrimstr("\n"))]' >>results
        i=$((i+1))
    done
    jq -cs . results >kernel
    "$checks" kernel kernel >outcome
    "$waiver_bin/leanchecker" Original
    cat outcome
)

trace_controls() {
    trace=${RETAIL_TRACE:-$(build retail_trace)}
    first=$here/../../../target/services-02/niuepay-vector/chain/measure
    second=$here/../../../target/services-02/niuepay-vector-rebuild/chain/measure
    "$reader" recordings "$work" "$MAKOTO_SAIL_SEGMENTS" >/dev/null
    trace_report "$first" "$work/pc0" "$work/pc1" >"$work/fetch"
    trace_report "$second" "$work/pc0" "$work/pc1" >"$work/rebuilt"
    : >"$work/refusals"
    : >"$work/empty"
    mkdir "$work/image-edit"
    "$reader" mutations "$work/image-edit" "$first" >/dev/null
    "$reader" mutations "$work" "$work/pc0" >/dev/null
    refusal "$reader" image "$work/image-edit/short" "$here/seed_project/images.json"
    for change in short flip; do
        refusal trace_report "$first" "$work/$change" "$work/pc1"
    done
    refusal trace_report "$first" "$work/pc0" "$work/empty"
    "$checks" swap "$work/kinds" >"$work/swap"
    "$schedule" batch 65535 "$work/kinds" >"$work/original"
    "$schedule" batch 65535 "$work/swap" >"$work/changed"
    refusal trace_report "$first" "$work/pc0" "$work/changed"
    jq -s . "$work/refusals" >"$work/trace-errors"
    "$reader" observed-trace "$work" >"$work/trace-summary"
    "$checks" trace cb083f09e11d8adb1e0cb72ca048af9e40b976f70be7df372641b2cf28a3a5f6 \
        "$work/trace-summary" "$work/trace-source" "$work/pc1" "$work/original" "$work/changed"
}

seed_controls
if [ -n "${MAKOTO_TEST_RETAIL_LEAN:-}" ] && [ -n "${MAKOTO_TEST_LEAN_BIN:-}" ]; then
    waiver_controls
fi
if [ -n "${MAKOTO_SAIL_SEGMENTS:-}" ]; then trace_controls; fi
