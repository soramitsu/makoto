#!/bin/sh
# Rebuild and verify the dynamically loadable compact String encoder.
set -eu
umask 077
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
native=$(CDPATH='' cd "$here/.." && pwd -P)
root=$(CDPATH='' cd "$native/../.." && pwd -P)
bench=$root/examples/norito/benchmark
usage() {
    echo 'usage: prepared_library.sh --package DIR --compiler MAKOTOC --kamotsu KAMOTSU'
    echo '       --ofuda FILE --core FILE --out DIR [--image FILE] [--policy FILE --reviews DIR]'
}
bad() { usage >&2; exit 2; }
package='' compiler='' verifier='' ofuda='' artifact='' out='' image='' policy='' reviews=''
while [ "$#" -gt 0 ]; do
    case $1 in -h|--help) usage; exit 0 ;; esac
    [ "$#" -gt 1 ] && [ -n "$2" ] || bad
    case $1 in
        --out) out=$2 ;;
        --package) package=$2 ;;
        --compiler) compiler=$2 ;;
        --kamotsu) verifier=$2 ;;
        --ofuda) ofuda=$2 ;;
        --core) artifact=$2 ;;
        --image) image=$2 ;;
        --policy) policy=$2 ;;
        --reviews) reviews=$2 ;;
        *) bad ;;
    esac
    shift 2
done
for arg in "$package" "$compiler" "$verifier" "$ofuda" "$artifact" "$out"; do
    [ -n "$arg" ] || bad
done
if [ -n "$policy$reviews" ] && { [ -z "$policy" ] || [ -z "$reviews" ]; }; then
    echo 'supply --policy and --reviews together' >&2
    exit 2
fi
mkdir -p "$out"
out=$(CDPATH='' cd "$out" && pwd -P)
package=$(CDPATH='' cd "$package" && pwd -P)
compiler=$(realpath "$compiler")
verifier=$(realpath "$verifier")
ofuda=$(realpath "$ofuda")
stage=$(mktemp -d "$out/proofs-XXXXXXXX")
tmp=$(mktemp -d "$out/.checking-XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
build() {
    name=${1##*/}
    dir=$tmp/formal/native/$1
    mkdir -p "$dir"
    cp -R "$native/$1/Kamotsu.toml" "$native/$1/src" "$dir/"
    if [ "$name" = prepared_adapter ]; then
        mkdir -p "$tmp/libraries/toml_v1"
        cp -R "$root/libraries/toml_v1/src" "$root/libraries/toml_v1/Kamotsu.toml" "$tmp/libraries/toml_v1/"
    fi
    "${KAMOTSU:-kamotsu}" --package "$dir" build >&2
    echo "$dir/target/debug/$name"
}
adapter=${MAKOTO_PREPARED_ADAPTER:-$(build release/prepared_adapter)}
linked=${MAKOTO_LINKED_LIBRARY:-$(build linked_library)}
reader=${MAKOTO_IMAGE_READER:-$(build image)}
mkdir "$stage/source"
cert=$stage/source/norito.ofuda
core=$stage/source/norito.core
library=$stage/library.core.json
cp "$ofuda" "$cert"
cp "$artifact" "$core"
cp -RP "${ofuda%.*}.evidence/." "$stage/source/norito.evidence"
set --
if [ -n "$policy" ]; then set -- --policy "$(realpath "$policy")" --reviews "$(realpath "$reviews")"; fi
"$verifier" --message-format json --package "$package" verify "$cert" "$core" "$@" > "$stage/source-replay.jsonl"
"$compiler" emit-core "$package" > "$library"
"$adapter" source "$stage" > "$tmp/source"
"$compiler" --message-format json obligations "$package" > "$tmp/records"
"$linked" obligations "$cert" "$tmp/records" > "$tmp/statements"

consumer=$stage/consumer
program=$consumer/benchmark.core.json
log=$consumer/compiler.log
mkdir -p "$consumer/src"
"$adapter" manifest "$package/Kamotsu.toml" "$package" "$consumer" > "$consumer/Kamotsu.toml"
cp "$bench/typed.mkt" "$consumer/src/main.mkt"
cp "$bench/typed.spec.mkt" "$consumer/src/main.spec.mkt"
(
    cd "$consumer"
    export KAMOTSU_EVIDENCE_CACHE=${KAMOTSU_EVIDENCE_CACHE:-"$root/target/norito-benchmark-evidence"}
    "$compiler" emit-core > "$program" 2> "$log"
    "$compiler" emit-c --release > codec.c 2>> "$log"
)
"$adapter" adapter "$program" "$here/prepared_adapter/bridge.c.in" > "$consumer/bridge.c"
"$adapter" consumer "$program" "$log"
(
    cd "$consumer"
    set -- -std=c11 -O3 -fwrapv -fno-strict-aliasing -fno-builtin -D_FORTIFY_SOURCE=0 -c
    cc "$@" bridge.c -o bridge.o
    cc "$@" "$bench/clock.c" -o clock.o
)
binary=$stage/libnorito_onecall.dylib
cc -dynamiclib -Wl,-no_fixup_chains -Wl,-install_name,@rpath/libnorito_onecall.dylib \
    -o "$binary" "$consumer/bridge.o"
if [ -n "$image" ]; then
    cmp "$binary" "$image" || { echo 'rebuilt library differs from the specified image' >&2; exit 1; }
fi
codesign --verify --strict "$binary"
echo '["_makoto_encode_prepared","_makoto_prepare","_makoto_free"]' > "$tmp/symbols"
"$reader" code "$binary" "$tmp/symbols" > "$tmp/code"
set -- makoto_encode_prepared makoto_prepare makoto_free
for name in "$@"; do "$reader" export "$binary" "_$name"; done > "$tmp/exports"
"$adapter" entries "$tmp/code" "$tmp/exports" > "$tmp/entries"
cc -x c - -o "$tmp/load" <<'C'
#include <dlfcn.h>
#include <stdio.h>
int main(int argc, char **argv) {
    if (argc != 5) return 2;
    void *library = dlopen(argv[1], RTLD_NOW | RTLD_LOCAL);
    if (!library) { fprintf(stderr, "%s\n", dlerror()); return 1; }
    for (int i = 2; i < argc; ++i) {
        if (!dlsym(library, argv[i])) { fprintf(stderr, "missing export %s\n", argv[i]); return 1; }
    }
    return 0;
}
C
"$tmp/load" "$binary" "$@"

# The archived verifier replays the source. The checkout's Kamotsu builds the observers.
sh "$here/benchmark_core.sh" "$binary" "$library" "$program" --no-log "$tmp/encoder.json" >/dev/null
sh "$here/encoder_contracts.sh" "$stage" "$tmp/machine.json" --image "$binary" --core "$library" >/dev/null
"$adapter" report "$stage" "$tmp" "$compiler" "$verifier" > "$tmp/prepared-library.json"
cp "$tmp/prepared-library.json" "$stage/prepared-library.json"
sh "$native/proof_store.sh" pack "$stage"
[ ! -d "$out/prepared-library.json" ] || exit 1
mv -f "$tmp/prepared-library.json" "$out/prepared-library.json"
echo "Verified $(jq -r .image_sha256 "$stage/prepared-library.json") in $stage"
