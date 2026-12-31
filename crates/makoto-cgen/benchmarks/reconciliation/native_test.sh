#!/bin/sh
# Check the reader launcher of the benchmark scripts in a private checkout
# with stand-in readers. A reader that fails, prints nothing or cannot be
# built must refuse without any output. Run it with sh and with bash.
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
dir=$(mktemp -d "${TMPDIR:-/tmp}/benchmark-native.XXXXXXXX")
finished=
trap 'status=$?; rm -rf "$dir"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
trap 'echo "stopped by a signal" >&2; exit 143' HUP INT TERM
bench=$dir/tree/crates/makoto-cgen/benchmarks/reconciliation
readers=$dir/tree/formal/native/reconciliation
mkdir -p "$bench" "$readers/timed_closure/src" "$readers/replay/src" "$readers/../image/src"
cp "$here/native.sh" "$bench/"
echo image >"$readers/../image/src/name"
echo timed_closure >"$readers/timed_closure/src/name"
echo timing_replay >"$readers/replay/src/name"
for package in "$readers/../image" "$readers/timed_closure" "$readers/replay"; do : >"$package/Kamotsu.toml"; done
# The stand-in compiler builds a program that prints its name and arguments.
# FAILED is a program that it refuses, SKIPPED one that it does not write.
cat >"$dir/kamotsu" <<'KAMOTSU'
#!/bin/sh
set -eu
[ "$1 $3" = '--package build' ] && [ -f "$2/Kamotsu.toml" ]
read -r name <"$2/src/name"
echo "$name" >>"$BUILDS"
echo "building $name"
[ "$name" != "$FAILED" ] || { echo 'proof refused' >&2; exit 1; }
[ "$name" != "$SKIPPED" ] || exit 0
mkdir -p "$2/target/debug"
printf '#!/bin/sh\necho "%s $*"\n' "$name" >"$2/target/debug/$name"
chmod +x "$2/target/debug/$name"
KAMOTSU
# This reader prints its arguments and the content of each named file.
cat >"$dir/reader" <<'READER'
#!/bin/sh
case ${1:-} in
    silent) exit 0 ;;
    fail) echo partial; echo 'wrong input' >&2; exit 3 ;;
esac
for value; do
    if [ -f "$value" ]; then printf '<%s>' "$(cat "$value")"; else printf '[%s]' "$value"; fi
done
READER
# The image host reports which readers it received.
cat >"$readers/batch_image.sh" <<'HOST'
#!/usr/bin/env bash
if [[ $1 == refuse ]]; then echo 'missing symbol' >&2; exit 1; fi
for tool in "$MACHO_IMAGE" "$TIMED_CLOSURE" "${BATCH_ADAPTER:-none}"; do printf '%s ' "${tool##*/}"; done
echo "$@"
HOST
chmod +x "$dir/kamotsu" "$dir/reader"
unset MACHO_IMAGE TIMED_CLOSURE BATCH_ADAPTER IMAGE_FIELDS VECTOR_CHECKS PATH_CONTROLS BASELINE_CHECKS
unset CAPTURE_ROWS PROJECTION_INPUTS PAYMENT_LINKS TIMING_REPLAY BENCHMARK_TOOLS
export KAMOTSU="$dir/kamotsu" BUILDS="$dir/builds" TMPDIR="$dir/tmp" FAILED='' SKIPPED=''
mkdir "$TMPDIR"
printf 'given data' >"$dir/data"
checks=0
run() {
    code=0
    "$shell" "$bench/native.sh" "$@" <"$dir/data" >"$dir/out" 2>"$dir/reason" || code=$?
    [ -z "$(ls "$TMPDIR")" ] || { echo "$shell left temporary files: $*" >&2; exit 1; }
    checks=$((checks+1))
}
unexpected() {
    echo "$shell has status $code for: $*" >&2
    cat "$dir/out" "$dir/reason" >&2
    exit 1
}
accept() {
    wanted=$1
    shift
    run "$@"
    [ "$code" = 0 ] && [ "$(cat "$dir/out")" = "$wanted" ] || unexpected "$@"
}
refuse() {
    refusal=$1 wanted=$2
    shift 2
    run "$@"
    [ "$code" = "$refusal" ] && [ ! -s "$dir/out" ] && grep -qF -- "$wanted" "$dir/reason" || unexpected "$@"
}
built() {
    [ "$(tr '\n' ' ' <"$BUILDS")" = "$1" ] || { echo "$shell built: $(cat "$BUILDS")" >&2; exit 1; }
    : >"$BUILDS"
}
: >"$BUILDS"
for shell in sh bash; do
    export TIMED_CLOSURE="$dir/reader"
    accept '[frame-edits][two words]<given data>[]' timed_closure frame-edits 'two words' - ''
    accept '<given data><given data>' timed_closure - -
    accept "$dir/reader" --path timed_closure
    refuse 1 'invalid Core inputs' timed_closure silent
    refuse 1 'invalid Core inputs' timed_closure
    refuse 3 'wrong input' timed_closure fail
    built ''
    unset TIMED_CLOSURE
    refuse 2 'unknown reader other' other
    refuse 2 'unknown reader ../image' ../image
    refuse 2 'usage:'
    refuse 2 'usage:' --path
    refuse 2 'set BENCHMARK_TOOLS' --path image
    built 'image '
    # Without a directory for the readers, each call builds its own.
    accept 'timed_closure frame 1' timed_closure frame 1
    accept 'timed_closure frame 2' timed_closure frame 2
    accept 'timing_replay a b' replay a b
    built 'timed_closure timed_closure timing_replay '
    FAILED=timed_closure
    refuse 1 'proof refused' timed_closure frame
    refuse 1 'proof refused' batch body IMAGE
    FAILED='' SKIPPED=timed_closure
    refuse 1 'No such file' timed_closure frame
    SKIPPED=''
    built 'timed_closure image timed_closure timed_closure '
    export BENCHMARK_TOOLS="$dir/tools.$shell"
    mkdir "$BENCHMARK_TOOLS"
    accept 'image.reader timed_closure.reader none body IMAGE *suffix' batch body IMAGE '*suffix'
    accept 'timed_closure frame 3' timed_closure frame 3
    accept "$BENCHMARK_TOOLS/image.reader" --path image
    export BATCH_ADAPTER="$dir/reader"
    accept 'image.reader timed_closure.reader reader adapter IMAGE' batch adapter IMAGE
    refuse 1 'missing symbol' batch refuse IMAGE
    built 'image timed_closure '
    [ "$(ls "$BENCHMARK_TOOLS" | tr '\n' ' ')" = 'image.reader timed_closure.reader ' ]
    unset BENCHMARK_TOOLS BATCH_ADAPTER
    # An offline kit holds the timing package next to the launcher.
    checkout=$bench bench=$dir/kit.$shell
    mkdir "$bench"
    cp -R "$readers/replay" "$here/native.sh" "$bench/"
    accept 'timing_replay manifest' replay manifest
    refuse 1 'No such file' timed_closure frame
    bench=$checkout
    built 'timing_replay '
done
if grep -nE '^ *(from|import) (arm|macho|core_binding)( |$)|mixes\.arm' "$here"/*.py >&2; then
    echo 'a benchmark script imports a module below formal/' >&2
    exit 1
fi
echo "benchmark readers passed ($checks calls)"
finished=yes
