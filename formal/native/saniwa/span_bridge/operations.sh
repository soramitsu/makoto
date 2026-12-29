#!/usr/bin/env bash
# The caller supplies a fresh job directory and its private image/Core files.
# The writers are selected by the checked image and Core readers each time.
declare here
span_tools() {
    image_reader=${MAKOTO_IMAGE_READER:-$(build_reader image)}
    core_tables=${MAKOTO_CORE_TABLES:-$(build_reader core_tables)}
    checked_calls=${MAKOTO_CHECKED_CALLS:-$(build_reader checked_calls)}
    span_bridge=${MAKOTO_SPAN_BRIDGE:-$(build_reader saniwa/span_bridge)}
    span_paths=${MAKOTO_SPAN_PATHS:-$(build_reader release/span_paths)}
    writer_trace=${MAKOTO_WRITER_TRACE:-$(build_reader release/writer_trace)}
    writer_source=${MAKOTO_WRITER_SOURCE:-$(build_reader release/writer_source)}
    portable_goals=${MAKOTO_PORTABLE_GOALS:-$(build_reader portable_goals)}
}

span_declarations() {
    local job=$1 family=$2 name
    "$image_reader" ranges "$job/image" "$job/core" >"$job/ranges"
    "$core_tables" select "$job/core" "$here/../checked_calls/span.json" "$job/ranges" "$job/image" >"$job/selected"
    "$checked_calls" bind "$job/selected" >"$job/ids"
    if [[ $family != spans ]]; then
        "$image_reader" linkage "$job/image" >"$job/linkage"
        cp "$here/../release/span_paths/edits.json" "$job/edits"
    fi
    "$span_bridge" prepare "$family" "$job" >"$job/machine"
    "$core_tables" digest-no-spans "$job/normalized" "$job/advance" >"$job/update"
    if [[ $family != spans ]]; then
        "$span_paths" audit-span "$job/audit" >"$job/audited"
    fi
    for name in field bytes; do
        "$writer_source" select "$job/$name.request" >"$job/$name.call"
        "$writer_source" call "$job/$name.call" >"$job/$name.length"
        "$writer_trace" "$job/$name.trace" >"$job/$name.result"
    done
    "$span_bridge" assemble "$family" "$job" "$here" >"$job/observations"
    "$portable_goals" "$job/observations" >"$job/source"
}
