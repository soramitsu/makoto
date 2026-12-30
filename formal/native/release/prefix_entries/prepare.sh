# shellcheck shell=sh
# Shared immutable image and Core selections for the prefix, container
# and Darwin memory-domain proofs. The driver sets
# native, release and work, sources literal_tools.sh and enters work.
prefix_bind() {
    reader=${MAKOTO_IMAGE_READER:-$(literal_build image)}
    tables=${MAKOTO_CORE_TABLES:-$(literal_build core_tables)}
    calls=${MAKOTO_CHECKED_CALLS:-$(literal_build checked_calls)}
    buffers=${MAKOTO_CHECKED_BUFFERS:-$(literal_build checked_buffers)}
    lengths=${MAKOTO_LENGTH_WRITE:-$(literal_build length_write)}
    entries=${MAKOTO_PREFIX_ENTRIES:-$(literal_build release/prefix_entries)}
    field=${MAKOTO_FIELD_TRACE:-$(literal_build release/field_trace)}
    span=${MAKOTO_SPAN_PATHS:-$(literal_build release/span_paths)}
    "$reader" ranges image core >ranges
    "$reader" linkage image >links
    "$tables" select core "$native/length_write/core.json" >selected
    "$lengths" bind selected >lengths
    "$tables" select core "$native/checked_buffers/fields.json" >selected
    "$buffers" bind-fields selected >buffers
    "$tables" select core "$native/checked_calls/span.json" >selected
    "$calls" bind selected >ids
}

prefix_field() {
    paths=${MAKOTO_FIELD_PATHS:-$(literal_build release/field_paths)}
    "$entries" field >body
    "$entries" metadata >metadata
    "$paths" cases >cases
    "$field" observe metadata body cases >observed
    "$field" widths >widths
    cp "$release/field_paths/partition.lean.inc" partition
}

prefix_bulk() {
    cp "$release/span_paths/container.lean.inc" container
    for kind in span text; do
        "$entries" "$kind-tail" >input
        "$span" "bulk-$kind" input >"$kind.bulk"
    done
}
