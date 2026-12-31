# shellcheck shell=sh
# Source this file with "here" set to the absolute scaling directory.
. "${here:?}/coco/build.sh"
tmp=$(mktemp -d "${TMPDIR:-/tmp}/scale-trace.XXXXXXXX")
tmp=$(CDPATH='' cd "$tmp" && pwd -P)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM

trace_build() {
    if [ "${1:-}" = --tests ]; then
        set -- -DMAKOTO_TEST
    elif [ -n "${MAKOTO_SCALE_TRACE:-}" ]; then
        driver=$MAKOTO_SCALE_TRACE
        case $driver in /*) ;; *) driver=$PWD/$driver ;; esac
        [ -x "$driver" ] || exit 1
        return
    fi
    root=$(CDPATH='' cd "$here/../../.." && pwd -P)
    seed=${MAKOTO_SEED:-$root/target/toolchain/makoto-seed}
    mkdir "$tmp/trace"
    cp "$here"/trace/src/*.mkt "$root"/libraries/serde_json/src/json_float*.mkt "$tmp/trace/"
    { echo 'mod json_float;'; cat "$here/trace/src/main.mkt"; } > "$tmp/trace/main.mkt"
    sh "$root/toolchain/maintainer/reference-input.sh" "$tmp/trace/main.mkt" "$tmp/src" \
        binary64 bytes csv decimal float_parse fs little_endian sha256 -- \
        json_float display measure probes > "$tmp/trace.input"
    "$seed" < "$tmp/trace.input" > "$tmp/trace.c"
    driver=$tmp/scale_trace
    "${CC:-cc}" -std=c11 -O2 -fwrapv -fno-strict-aliasing -Werror=return-type "$@" \
        "$tmp/trace.c" -o "$driver"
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
