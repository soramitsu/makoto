#!/bin/sh
# Stage private copies for the existing independent verifiers. Publish only
# after Makoto has matched every returned identity to these inputs.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
image="" core="" log="" out="" replay="" extra="" program="" sweep=standard record=false kamotsu=kamotsu
usage() {
    echo "usage: $0 --image FILE --core FILE --log FILE --out DIR [--sweep standard|short] [--short-log FILE] [--replay-frame FILE] [--benchmark-core FILE] [--record-all] [--kamotsu PATH]"
    exit "$1"
}
while [ "$#" -gt 0 ]; do
    case $1 in
        --help|-h) usage 0 ;;
        --record-all) record=true; shift; continue ;;
    esac
    [ -n "${2:-}" ] || usage 2 >&2
    case $1 in
        --image) image=$2 ;;
        --core) core=$2 ;;
        --log) log=$2 ;;
        --out) out=$2 ;;
        --replay-frame) replay=$2 ;;
        --short-log) extra=$2 ;;
        --benchmark-core) program=$2 ;;
        --sweep) sweep=$2 ;;
        --kamotsu) kamotsu=$2 ;;
        *) usage 2 >&2 ;;
    esac
    shift 2
done
[ -n "$image" ] && [ -n "$core" ] && [ -n "$log" ] && [ -n "$out" ] || usage 2 >&2
case $sweep in standard) ;; short) [ -z "$extra" ] || usage 2 >&2 ;; *) usage 2 >&2 ;; esac
mkdir -p "$out"
out=$(CDPATH='' cd "$out" && pwd)
tmp=$(mktemp -d "$out/.checking-XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
stage=$tmp/proofs
name=proofs-${tmp##*-}
mkdir "$stage" "$tmp/driver" "$tmp/timings"
cp "$image" "$stage/string-benchmark"
cp "$core" "$stage/library.core.json"
cp "$log" "$stage/string.log"
if [ -n "$extra" ]; then cp "$extra" "$stage/short.log"; fi
if [ -n "$program" ]; then cp "$program" "$stage/benchmark.core.json"; fi
cp -R "$here/bench/Kamotsu.toml" "$here/bench/src" "$tmp/driver/"
cp -R "$here/../timings/Kamotsu.toml" "$here/../timings/src" "$tmp/timings/"
"$kamotsu" --package "$tmp/driver" build
"$kamotsu" --package "$tmp/timings" build
binder=$tmp/driver/target/debug/bind_benchmark
timings=$tmp/timings/target/debug/check_timings
digest() { "$binder" "$1" --digest; }
set --
if [ "$record" = true ]; then set -- --record-all; fi
"$timings" "$stage/string-benchmark" "$stage/string.log" --sweep "$sweep" "$@" > "$tmp/primary"
if [ -n "$extra" ]; then
    "$timings" "$stage/string-benchmark" "$stage/short.log" --sweep short "$@" > "$tmp/short"
fi
set --
if [ -n "$replay" ]; then set -- --replay-frame "$replay"; fi
"$here/encoder_contracts.sh" "$stage" "$tmp/contracts" --kamotsu "$kamotsu" "$@"
{
    printf '{"image":'
    digest "$stage/string-benchmark"
    printf ',"core":'
    digest "$stage/library.core.json"
    printf ',"log":'
    digest "$stage/string.log"
    printf ',"proof_directory":"%s","record_all":%s,"sweep":"%s","proof":' "$name" "$record" "$sweep"
    cat "$tmp/contracts"
    printf ',"timings":'
    cat "$tmp/primary"
    if [ -n "$extra" ]; then
        printf ',"short_log":'
        digest "$stage/short.log"
        printf ',"short_timings":'
        cat "$tmp/short"
    fi
    if [ -n "$program" ]; then
        printf ',"benchmark_program":['
        comma=
        for file in "$stage/string.log" "$stage/short.log"; do
            if [ -f "$file" ] && grep -q 'Core sha256:' "$file"; then
                "$here/benchmark_core.sh" "$stage/string-benchmark" "$stage/library.core.json" \
                    "$stage/benchmark.core.json" "$file" "$tmp/bound" --kamotsu "$kamotsu" >&2
                printf '%s' "$comma"
                cat "$tmp/bound"
                comma=,
            fi
        done
        printf ']'
    fi
    printf '}\n'
} > "$tmp/verified"
# The binder validates syntax and preserves arbitrary-width number tokens.
"$binder" "$tmp/verified" > "$stage/benchmark.json"
cp "$stage/benchmark.json" "$tmp/latest"
[ ! -e "$out/$name" ] && [ ! -L "$out/$name" ] || exit 1
mv "$stage" "$out/$name"
mv -f "$tmp/latest" "$out/benchmark.json"
