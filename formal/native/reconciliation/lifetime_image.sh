#!/usr/bin/env bash
source "$(dirname "$0")/linked_image.sh"

# Feed one structural record to both the Lean-list reader and the
# independent machine interpreter. Each reader applies its own controls.
release_checks() {
    local mode=$1 literal=literal index=0 module
    LIFETIME_WORDS=${LIFETIME_WORDS:-$(build_reader lifetime_words)}
    ACQUIRE_WORDS=${ACQUIRE_WORDS:-$(build_reader acquire_words)}
    if [[ $mode == controls ]]; then literal=literal-controls; fi
    for module in LifetimeImage LifetimeImage LifetimeFailureImage LifetimeFailureFrame; do
        "$BOUNDARY_BINDINGS" lifetime-request "$work/record" "$index" >"$work/request"
        "$ACQUIRE_WORDS" "$literal" "$here/$module.lean" "$work/request" >"$work/$index"
        index=$((index + 1))
    done
    "$LIFETIME_WORDS" summary "$work/record" >"$work/summary"
    if [[ $mode == controls ]]; then
        "$LIFETIME_WORDS" controls "$work/record" >"$work/changes"
        "$BOUNDARY_BINDINGS" lifetime-tested "$work/record" "$work/summary" \
            "$work/0" "$work/1" "$work/2" "$work/3" "$work/changes"
    else
        "$BOUNDARY_BINDINGS" lifetime-complete "$work/record" "$work/summary"
    fi
}

linked_image lifetime "$@"
