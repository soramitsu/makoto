#!/usr/bin/env bash
# Run the same interpreters and independent readers as --output, starting
# at the authenticated instruction bytes. No archive or image is required.
source "$(dirname "$0")/receipt_probe.sh"
reservation_init
bin=$2

refuse() {
    if "$@" >"$work/unexpected" 2>"$work/error"; then
        echo "accepted $*" >&2
        exit 1
    fi
    test ! -s "$work/unexpected"
}

bad_inputs() {
    local program=$1 data=$2 kind=$3
    cp "$data" "$work/long"
    printf x >>"$work/long"
    refuse "$program" --sample extra <"$data"
    grep -q '^usage: ' "$work/error"
    refuse "$program" <"$work/empty"
    grep -Eq '^short (generator|push) input$' "$work/error"
    refuse "$program" <"$work/long"
    grep -Eq '^(extra|trailing) (generator|push) input$' "$work/error"
    cp "$here/${kind}_probe.mkt" "$work/changed.mkt"
    printf '\n' >>"$work/changed.mkt"
    refuse sh "$here/receipt_build.sh" "$kind" "$work/untrusted" "$work/changed.mkt"
    grep -Fxq "different $kind interpreter input" "$work/error"
    test ! -e "$work/untrusted"
}

digest() {
    if command -v sha256sum >/dev/null; then sha256sum <"$1" | cut -c1-64
    else shasum -a 256 <"$1" | cut -c1-64
    fi
}

# Preserve the original byte encoding, including all 64-bit counters.
# An updated source identity is the only permitted difference.
expected() {
    local kind=$1 archived=$2 replay=$3
    local interpreter generator
    interpreter=$(digest "$here/${kind}_probe.mkt")
    generator=$(digest "$here/refill_probe.mkt")
    sed -E -e "s/(\"interpreter_sha256\": \")[0-9a-f]{64}/\\1$interpreter/" \
        -e "s/(\"generator_interpreter_sha256\": \")[0-9a-f]{64}/\\1$generator/" \
        "$archived" >"$work/expected"
    cmp "$work/expected" "$replay"
    cp "$replay" "$work/bad"
    printf ' ' >>"$work/bad"
}

case $1 in
    seed)
        SEED_WORDS=$bin
        src=$here/seed_words
        base64 -d <"$src/words.b64" >"$work/spans"
        seed_prepare
        seed_execute
        bad_inputs "$work/seed" "$work/binary" seed
        base64 -d <"$src/sample.gz.b64" | gzip -dc >"$work/frozen"
        cmp "$work/frozen" "$work/sample"
        "$work/seed" --sample <"$work/binary" >"$work/short"
        cmp "$work/frozen" "$work/short"
        "$bin" report >"$work/independent"
        cmp "$work/independent" "$src/report.json"
        expected seed "$work/independent" "$work/report"
        "$bin" summary-controls "$work/report"
        "$bin" reproduces "$work/independent" "$work/report" >/dev/null
        "$bin" reproduces "$work/report" "$work/report" >/dev/null
        refuse "$bin" reproduces "$work/report" "$work/independent"
        refuse "$bin" reproduces "$work/independent" "$work/bad"
        refuse "$bin" reproduces "$work/bad" "$work/bad"
        ;;
    refill)
        REFILL_WORDS=$bin
        src=$here/refill_words
        cp "$src/machine.json" "$work/generator.json"
        cp "$src/machine.json" "$work/push.json"
        receipt_prepare push
        receipt_execute push
        bad_inputs "$work/generator" "$work/generator.input" refill
        bad_inputs "$work/push" "$work/push.input" push
        base64 -d <"$src/synthetic.gz.b64" | gzip -dc >"$work/frozen"
        cmp "$work/frozen" "$work/sample"
        # Each edit set owns its numbered inputs and expected diagnostics.
        (
            mkdir "$work/edits"
            cp "$work/generator" "$work/generator.input" "$work/edits/"
            work=$work/edits
            probe_edits generator '' --sample
            base64 -d <"$src/sample.gz.b64" | gzip -dc >"$work/frozen"
            cmp "$work/frozen" "$work/sample"
        )
        old=$src/report.json
        paths=$src/paths.json
        expected refill "$old" "$work/generated"
        "$bin" summary-controls "$work/generated"
        "$bin" archive-fresh "$old" "$old" "$old" "$work/generated" >/dev/null
        refuse "$bin" archive-fresh "$work/generated" "$old" "$old" "$old"
        refuse "$bin" archive-fresh "$old" "$old" "$old" "$work/bad"
        grep -Fxq 'different fresh generator replay' "$work/error"
        expected push "$src/push.json" "$work/report"
        "$bin" push-summary-controls "$work/report"
        "$bin" push-compare "$work/report" "$work/generated" >/dev/null
        "$bin" push-archive-fresh "$src/push.json" "$old" "$paths" "$work/report" >/dev/null
        refuse "$bin" push-archive-fresh "$work/report" "$old" "$paths" "$src/push.json"
        refuse "$bin" push-archive-fresh "$src/push.json" "$old" "$paths" "$work/bad"
        grep -Fxq 'different fresh push replay' "$work/error"
        refuse "$bin" push-trace "$old" "$work/columns"
        grep -Fxq 'changed push observations' "$work/error"
        ;;
    *) exit 2 ;;
esac
