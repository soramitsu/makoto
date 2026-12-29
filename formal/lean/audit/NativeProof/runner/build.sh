# Sourced by the drivers. Build once per complete run, outside the source tree.
tmp=$(mktemp -d "${TMPDIR:-/tmp}/proof-audit.XXXXXXXX")
tmp=$(CDPATH='' cd "$tmp" && pwd -P)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM

build_audit() {
    local package=$1
    mkdir "$tmp/$package"
    cp -R "$here/$package/Kamotsu.toml" "$here/$package/src" "$tmp/$package/"
    "${KAMOTSU:-kamotsu}" --package "$tmp/$package" build >&2
}

if [[ -z ${NATIVE_PROOF_AUDIT:-} ]]; then
    build_audit runner
    NATIVE_PROOF_AUDIT="$tmp/runner/target/debug/proof_audit"
fi
export NATIVE_PROOF_AUDIT
