# Shared by both loop checks. Place all generated artifacts in a private tree.
work=$(mktemp -d "${TMPDIR:-/tmp}/loop-audit.XXXXXXXX")
work=$(cd "$work" && pwd -P)
trap 'rm -r "$work"' EXIT
trap 'exit 1' INT TERM HUP
if [[ -z ${LOOP_AUDIT:-} ]]; then
    mkdir "$work/tool"
    cp -R "$data"/{Kamotsu.toml,src} "$work/tool/"
    "${KAMOTSU:-kamotsu}" --package "$work/tool" build >&2
    LOOP_AUDIT="$work/tool/target/debug/loop_audit"
fi
