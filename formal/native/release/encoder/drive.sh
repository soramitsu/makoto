# shellcheck shell=sh
# The shell only stages immutable inputs and invokes the proof engines.
# Keep diagnostic output separate from the binder's published JSON.
tmp=$(mktemp -d "${TMPDIR:-/tmp}/encoder-binding.XXXXXXXX")
pending=
trap 'rm -rf "$tmp"; if [ -n "$pending" ]; then rm -f "$pending"; fi' EXIT
trap 'exit 1' HUP INT TERM
mkdir "$tmp/pkg"
cp -R "$here/encoder/Kamotsu.toml" "$here/encoder/src" "$tmp/pkg/"
cp "$image" "$tmp/image"
cp "$core" "$tmp/library"
if ! "$kamotsu" --package "$tmp/pkg" build > "$tmp/build.log" 2>&1; then
    cat "$tmp/build.log" >&2
    exit 1
fi
driver=$tmp/pkg/target/debug/encoder_binding
engine() {
    task=$1
    shift
    KAMOTSU="$kamotsu" "${PYTHON:-python3}" -B "$here/encoder/engines.py" "$task" "$tmp/image" "$@" >&2
}
publish() {
    [ ! -d "$output" ] || exit 1
    pending=$(mktemp "$output.XXXXXXXX")
    "$driver" "$@" > "$pending"
    mv -f "$pending" "$output"
    pending=
}
