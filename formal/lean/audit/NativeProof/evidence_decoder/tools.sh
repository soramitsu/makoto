# Shared plumbing for the dispatcher and typed-reader audits. Callers
# supply absolute here, root and work directories.
build_observer() {
    local name=$1
    mkdir "$work/$name"
    cp -R "$here/$name"/{Kamotsu.toml,src} "$work/$name/"
    "${KAMOTSU:-kamotsu}" --package "$work/$name" build >&2
}

inspect_source() {
    if [[ -z ${EVIDENCE_SCHEMA:-} ]]; then
        build_observer evidence_schema
        EVIDENCE_SCHEMA="$work/evidence_schema/target/debug/evidence_schema"
    fi
    if [[ -z ${EVIDENCE_DECODER:-} ]]; then
        build_observer evidence_decoder
        EVIDENCE_DECODER="$work/evidence_decoder/target/debug/evidence_decoder"
    fi
    "$EVIDENCE_SCHEMA" declarations "$root" "$here/evidence_schema" > "$work/schema"
    "$EVIDENCE_DECODER" source "$root" "$here" "$work/schema" > "$work/EvidenceSource.lean"
}

generate_payloads() {
    if [[ -z ${EVIDENCE_WIRE:-} ]]; then
        build_observer evidence_wire
        EVIDENCE_WIRE="$work/evidence_wire/target/debug/evidence_wire"
    fi
    "$EVIDENCE_WIRE" payloads "$work/schema" "$here/evidence_wire/edits.json" makoto-linear/3 > "$work/direct"
    "$EVIDENCE_DECODER" services "$here/evidence_wire/edits.json" "$here/evidence_decoder/routes.json" > "$work/services"
}

compile_observer() {
    (cd "$root" && cargo build --offline --locked -p makoto-base --message-format=json) > "$work/cargo.jsonl"
    bash "$here/interpreter_driver.sh" --evidence "$work/cargo.jsonl" "$1" "$2"
}
