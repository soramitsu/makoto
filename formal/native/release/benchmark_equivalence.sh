#!/bin/sh
# Stage the claimed archive and the candidate separately. Only publish after
# the transfer checker accepts the two loaded programs and all observations.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
usage() {
    echo "usage: $0 --reference-report FILE --reference-sha256 DIGEST --image FILE --core FILE --benchmark-core FILE --log FILE --short-log FILE --out FILE [--build-log FILE] [--require-faster] [--rust-checkout DIR --rust-rlib FILE] [--kamotsu PATH]"
    exit "$1"
}
kamotsu=${KAMOTSU:-kamotsu}
python=${PYTHON:-python3}
prior='' digest='' image='' core='' program='' standard='' short='' build='' out='' checkout='' rlib='' strict=0
while [ "$#" -gt 0 ]; do
    case $1 in
        -h|--help) usage 0 ;;
        --require-faster) strict=1; shift; continue ;;
    esac
    [ -n "${2:-}" ] || usage 2 >&2
    case $1 in
        --reference-report) prior=$2 ;;
        --reference-sha256) digest=$2 ;;
        --image) image=$2 ;;
        --core) core=$2 ;;
        --benchmark-core) program=$2 ;;
        --log) standard=$2 ;;
        --short-log) short=$2 ;;
        --build-log) build=$2 ;;
        --out) out=$2 ;;
        --rust-checkout) checkout=$2 ;;
        --rust-rlib) rlib=$2 ;;
        --kamotsu) kamotsu=$2 ;;
        *) usage 2 >&2 ;;
    esac
    shift 2
done
for required in "$prior" "$digest" "$image" "$core" "$program" "$standard" "$short" "$out"; do
    [ -n "$required" ] || usage 2 >&2
done
if [ -n "$checkout" ] || [ -n "$rlib" ]; then
    [ -n "$checkout" ] && [ -n "$rlib" ] || usage 2 >&2
fi
tmp=$(mktemp -d "${TMPDIR:-/tmp}/proof-transfer.XXXXXXXX")
tmp=$(CDPATH='' cd "$tmp" && pwd -P)
pending=
trap 'rm -rf "$tmp"; if [ -n "$pending" ]; then rm -f "$pending"; fi' EXIT
trap 'exit 1' HUP INT TERM
compile() {
    mkdir "$tmp/$1"
    cp -R "$2/Kamotsu.toml" "$2/src" "$tmp/$1/"
    "$kamotsu" --package "$tmp/$1" build >&2
}
compile transfer "$here/equivalence"
checker=$tmp/transfer/target/debug/proof_transfer
cp "$prior" "$tmp/prior"
printf '%s' "$digest" > "$tmp/expected"
archive=$(cd "$tmp" && "$checker" archive)
dir=$(dirname "$prior")/$archive
name=$(realpath "$prior")
jq -n --arg name "$name" '$name' > "$tmp/name"
cp "$dir/string-benchmark" "$tmp/original"
cp "$dir/library.core.json" "$tmp/prior.library"
cp "$image" "$tmp/candidate"
cp "$core" "$tmp/library"
cp "$program" "$tmp/program"
cp "$standard" "$tmp/standard.log"
cp "$short" "$tmp/short.log"
if [ -n "$build" ]; then cp "$build" "$tmp/build.log"; fi
codesign --verify --strict "$tmp/original"
codesign --verify --strict "$tmp/candidate"

compile timings "$here/../timings"
timings=$tmp/timings/target/debug/check_timings
set --
if [ "$strict" -eq 0 ]; then set -- --record-all; fi
"$timings" "$tmp/candidate" "$tmp/standard.log" --sweep standard "$@" > "$tmp/standard.json"
"$timings" "$tmp/candidate" "$tmp/short.log" --sweep short "$@" > "$tmp/short.json"

compile encoder "$here/encoder"
binder=$tmp/encoder/target/debug/encoder_binding
compile image "$here/../image"
inspect=$tmp/image/target/debug/image
export KAMOTSU="$kamotsu"
for binary in original candidate; do
    "$inspect" model "$tmp/$binary" > "$tmp/$binary.model"
done
for input in prior.library library program; do
    binary=candidate
    if [ "$input" = prior.library ]; then binary=original; fi
    "$python" -IB "$here/encoder/engines.py" obligation "$tmp/$binary" \
        "$tmp/$input.info" "$tmp/$input" "$tmp/$input.goal"
done
{
    printf '['
    comma=
    for source in standard.log short.log build.log; do
        if [ "$source" = build.log ]; then
            [ -n "$build" ] || continue
        elif ! grep -q 'Core sha256:' "$tmp/$source"; then
            continue
        fi
        printf '%s{"log":"%s","program":' "$comma" "$source"
        "$binder" program "$tmp/candidate" "$tmp/library" "$tmp/program" \
            "$tmp/program.goal" "$tmp/program.info" "$tmp/library.goal" "$tmp/library.info" "$tmp/$source"
        if [ -n "$checkout" ]; then
            "$here/../../../examples/norito/benchmark/rust_reference.sh" check \
                "$tmp/$source" "$checkout" "$rlib" > "$tmp/reference"
            printf ',"rust":'
            jq -cSj . "$tmp/reference"
        fi
        printf '}'
        comma=,
    done
    printf ']\n'
} > "$tmp/builds"
if [ -z "$comma" ]; then
    echo 'A build log identifying the benchmark executable and its Core is required.' >&2
    exit 1
fi
mkdir -p "$(dirname "$out")"
[ ! -d "$out" ] || exit 1
pending=$(mktemp "$out.XXXXXXXX")
(cd "$tmp" && "$checker" transfer) > "$pending"
jq -er '"Transferred \(.completion_partitions|length) return proofs across \(.identical_executable_instruction_bytes) identical instruction bytes"' "$pending"
mv -f "$pending" "$out"
pending=
