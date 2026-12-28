#!/usr/bin/env bash
# Qualify the locked serde expansion and exercise the compiled encoder.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
root=$(cd "$here/../../../.." && pwd -P)
usage() { echo "usage: $0 [--write] [--mutations]"; }
mutations=0
write=0
for flag in "$@"; do
    case "$flag" in
        --write) write=1 ;;
        --mutations) mutations=1 ;;
        --help|-h) usage; exit 0 ;;
        *) usage >&2; exit 2 ;;
    esac
done
work=$(mktemp -d "${TMPDIR:-/tmp}/serde-certificate.XXXXXXXX")
work=$(cd "$work" && pwd -P)
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
. "$here/evidence_decoder/tools.sh"
inspect_source
"$EVIDENCE_DECODER" items "$root" "$here" "$work/schema" > "$work/items"
if [[ -z ${SERDE_CERTIFICATE:-} ]]; then
    build_observer serde_certificate
    SERDE_CERTIFICATE="$work/serde_certificate/target/debug/serde_certificate"
fi
src="$here/serde_certificate"
(cd "$root" && cargo build --offline --locked -p kamotsu --lib --message-format=json) > "$work/cargo.jsonl"
"$SERDE_CERTIFICATE" libraries "$work/cargo.jsonl" "$src/locks.json" > "$work/libs"
deps=()
for name in serde serde_json makoto_base; do
    IFS= read -r library
    deps+=(--extern "$name=$library" -L "dependency=${library%/*}")
done < "$work/libs"

# Only the source expansion needs the compiler's unstable print option.
"$SERDE_CERTIFICATE" schema "$work/items" > "$work/schema.rs"
RUSTC_BOOTSTRAP=1 "${RUSTC:-rustc}" --edition=2021 --crate-type lib -Zunpretty=expanded \
    "${deps[@]}" "$work/schema.rs" > "$work/expanded.rs"
"$SERDE_CERTIFICATE" derive "$work/items" "$work/expanded.rs"
"$SERDE_CERTIFICATE" source "$work/items" "$src/source.lean.in" > "$work/Serializer.lean"
if (( ! write )); then
    cmp "$here/SerdeCertificateSource.lean" "$work/Serializer.lean"
fi
if (( mutations )); then
    "$SERDE_CERTIFICATE" mutations "$work/items" "$work/expanded.rs" "$src/derived.json"
    "$SERDE_CERTIFICATE" stage "$root" "$work" "$src/source-edits.json" > "$work/plan"
    while IFS= read -r name; do
        dir="$work/$name"
        if "$EVIDENCE_SCHEMA" declarations "$dir" "$here/evidence_schema" \
                > "$dir/schema" 2> "$dir/diagnostic"; then
            "$EVIDENCE_DECODER" items "$dir" "$here" "$dir/schema" > "$dir/items"
            "$SERDE_CERTIFICATE" source "$dir/items" "$src/source.lean.in" > "$dir/Serializer.lean"
            printf '0\n'
        else
            printf '%s\n' "$?"
        fi
    done < "$work/plan" > "$work/statuses"
    "$SERDE_CERTIFICATE" observed "$src/source-edits.json" "$work/statuses" \
        "$work/Serializer.lean" "$work/changed-0/Serializer.lean"
fi

"$SERDE_CERTIFICATE" observer "$work/items" "$src/observe.rs.in" > "$work/observe.rs"
"${RUSTC:-rustc}" --edition=2021 "$work/observe.rs" -o "$work/observe" "${deps[@]}"
"$SERDE_CERTIFICATE" input "$work/items" > "$work/input"
"$SERDE_CERTIFICATE" expected "$work/items" > "$work/expected"
"$work/observe" < "$work/input" > "$work/actual"
cmp "$work/expected" "$work/actual"
if (( write )); then
    cp "$work/Serializer.lean" "$here/SerdeCertificateSource.lean"
fi
"$SERDE_CERTIFICATE" summary "$work/items" "$work/actual" "$mutations"
