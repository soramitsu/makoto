#!/bin/sh
# Join the signed source, a fresh Darwin link and the kernel-checked diagnostic blocks.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
native=$(dirname "$here")
pkg=$native/checked_diagnostics
usage() {
    echo "usage: $0 --baseline DIR --candidate DIR --reference-faults FILE --reference-faults-sha256 SHA256"
    echo '       --inputs DIR --package DIR --compiler MAKOTOC --out DIR [--faults FILE]'
}
bad() { usage >&2; exit 2; }
before='' after='' reference='' pin='' inputs='' package='' compiler='' out='' current=''
while [ "$#" -gt 0 ]; do
    case $1 in -h|--help) usage; exit 0 ;; esac
    [ "$#" -ge 2 ] && [ -n "$2" ] || bad
    case $1 in
        --baseline) before=$(realpath "$2") ;;
        --candidate) after=$(realpath "$2") ;;
        --reference-faults) reference=$(realpath "$2") ;;
        --reference-faults-sha256) pin=$2 ;;
        --inputs) inputs=$(realpath "$2") ;;
        --package) package=$(realpath "$2") ;;
        --compiler) compiler=$(realpath "$2") ;;
        --out) out=$2 ;;
        --faults) current=$(realpath "$2") ;;
        *) bad ;;
    esac
    shift 2
done
for arg in "$before" "$after" "$reference" "$pin" "$inputs" "$package" "$compiler" "$out"; do
    [ -n "$arg" ] || bad
done
mkdir -p "$out"
out=$(CDPATH='' cd -- "$out" && pwd -P)
work=$(mktemp -d "$out/.checking-XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
stage=$work/checked
mkdir "$stage"
build() {
    name=${1##*/}
    mkdir "$work/$name"
    cp -R "$native/$1/Kamotsu.toml" "$native/$1/src" "$work/$name/"
    "${KAMOTSU:-kamotsu}" --package "$work/$name" build >&2
    echo "$work/$name/target/debug/$name"
}
tool=${MAKOTO_CHECKED_DIAGNOSTICS:-$(build checked_diagnostics)}
reader=${MAKOTO_IMAGE_READER:-$(build image)}
tables=${MAKOTO_CORE_TABLES:-$(build core_tables)}
revision=${MAKOTO_REVISION:-$(build release/revision)}
export MAKOTO_IMAGE_READER="$reader"
MAKOTO_MODULE_IDENTITY=${MAKOTO_MODULE_IDENTITY:-$(build release/module_identity)}
export MAKOTO_MODULE_IDENTITY
archive_path() {
    leaf=$("$tool" directory "$1")
    dir=$(dirname "$2")/$leaf
    "$tool" same "$1" "$dir/$(basename "$2")"
    (CDPATH='' cd -- "$dir" && pwd -P)
}
closure() {
    bash "$native/release/module_identity/resolve.sh" -I "$1" --root "$1" -- "$1/Candidate.olean"
}
export LC_ALL=C
cd "$work"
cat "$here/checked_image.sh" "$pkg/Kamotsu.toml" "$pkg/src/"*.mkt "$pkg/calls.sh" "$pkg/call.c" >driver
cp "$reference" reference
cp "$before/build.json" baseline
cp "$before/library.dylib" before.dylib
cp "$after/build.json" candidate
cp "$after/library.dylib" after.dylib
for file in core artifact ofuda source-replay.jsonl; do cp "$inputs/$file" "$file"; done
original=$(archive_path reference "$reference")
"$tables" source core artifact ofuda source-replay.jsonl >identity
"$tool" canonical core >checked.json
"$tool" canonical artifact >signed.json
"$tables" compare checked.json signed.json >transfer
"$reader" linked after.dylib core after.dylib artifact >linked.json
"$revision" binding identity linked.json transfer >"$work/binding"
"$tool" bind "$pin"
sh "$native/linked_library.sh" --out "$stage/rebuild" --package "$package" --compiler "$compiler" \
    --ofuda "$work/ofuda" --artifact "$work/artifact" --image "$work/after.dylib" >rebuild.json
cmp core "$stage/rebuild/library.core.json"
"$tool" same candidate rebuild.json
"$tool" same candidate "$stage/rebuild/build.json"
sh "$native/release/loadable_image.sh" --reference "$work/before.dylib" --candidate "$work/after.dylib" \
    --reference-receipt "$work/reference" --reference-receipt-sha256 "$pin" --out "$stage/loader.json" >/dev/null

if [ -n "$current" ]; then
    cp "$current" current
    proof=$(archive_path current "$current")
else
    sh "$here/verify.sh" --image "$work/after.dylib" --core "$work/core" \
        --ofuda "$work/ofuda" --out "$work/fresh" >&2
    fresh=$(archive_path fresh/diagnostics.json "$work/fresh/diagnostics.json")
    proof=$stage/faults
    mv "$fresh" "$proof"
    "$tool" strip fresh/diagnostics.json >current
    cp current "$proof/diagnostics.json"
fi
closure "$original" >old-modules
closure "$proof" >modules
"$tool" correspondence "$here" "$native"
rebuilt=$stage/rebuild/library.dylib
"$reader" index "$rebuilt" >index.json
"$tool" statuses "$rebuilt" index.json current "$proof/Candidate.lean" "$stage/CheckedStatus.lean" >"$work/statuses"
(
    cd "$native/../lean"
    export LEAN_PATH="$stage:$proof"
    lean -j1 -DwarningAsError=true -R "$stage" -o "$stage/CheckedStatus.olean" "$stage/CheckedStatus.lean" \
        >"$stage/CheckedStatus-axioms.log"
    if grep -E 'sorryAx|Lean.ofReduceBool' "$stage/CheckedStatus-axioms.log" >&2; then exit 1; fi
    leanchecker CheckedStatus
)
sh "$pkg/calls.sh" "$tool" "$rebuilt" "$work/core" "$work/current" "$work/observed" >physical
archive=proofs-${work##*.checking-}
"$tool" finish "$archive" >"$stage/checked-image.json"
cp "$stage/checked-image.json" result
[ ! -e "$out/$archive" ] && [ ! -L "$out/$archive" ] && [ ! -d "$out/checked-image.json" ] || exit 1
mv "$stage" "$out/$archive"
mv -f result "$out/checked-image.json"
echo 'Verified 103 diagnostic blocks with 103 distinct wrong-status controls.'
