# shellcheck shell=sh
# Source this file with "here" set to the absolute scaling directory.
# Keep private package locks, generated solver sources and COCO state off-tree.
. "${here:?}/coco/build.sh"
# The launchers select the working solver or a historical source tree.
# shellcheck disable=SC2034
source_dir=$here/../../../crates/makoto-learn/src
kamotsu=${KAMOTSU:-kamotsu}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/scale-trace.XXXXXXXX")
tmp=$(CDPATH='' cd "$tmp" && pwd -P)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM

trace_build() {
    if [ -n "${MAKOTO_SCALE_TRACE:-}" ]; then
        driver=$MAKOTO_SCALE_TRACE
        case $driver in /*) ;; *) driver=$PWD/$driver ;; esac
        [ -x "$driver" ] || exit 1
        return
    fi
    kamotsu=$(command -v "$kamotsu")
    case $kamotsu in /*) ;; *) kamotsu=$PWD/$kamotsu ;; esac
    pkg=$tmp/examples/learn-minimize/scaling/trace
    lib=$tmp/libraries/serde_json
    mkdir -p "$pkg" "$lib/src"
    cp -R "$here/trace/src" "$here/trace/Kamotsu.toml" "$pkg/"
    cp "$here"/../../../libraries/serde_json/src/json_float*.mkt "$lib/src/"
    sed 's/^modules = .*/modules = ["json_float"]/' "$here/../../../libraries/serde_json/Kamotsu.toml" > "$lib/Kamotsu.toml"
    "$kamotsu" --package "$pkg" build >&2
    driver=$pkg/target/debug/scale_trace
}

unpack() {
    case $1 in *.gz) gzip -dc "$1" ;; *) cat "$1" ;; esac
}

trace_file() {
    if [ -f "$1.csv" ]; then cat "$1.csv"; else gzip -dc "$1.csv.gz"; fi
}

capture() {
    "$tmp/coco-record" trace "$tmp/$1/learn.so" < "$2" > "$3"
}

reserve() {
    (set -C; : > "$1") || { echo "cannot create $1" >&2; exit 1; }
}
