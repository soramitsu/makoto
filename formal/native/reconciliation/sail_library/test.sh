#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    mkdir -p "$work/check/src"
    cp "$here/Kamotsu.toml" "$work/check/"
    cp "$here/ustar_check.mkt" "$work/check/src/main.mkt"
    "${KAMOTSU:-kamotsu}" --package "$work/check" build >&2
    "$work/check/target/debug/sail_library"
    cp -R "$here/src" "$here/Kamotsu.toml" "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    SAIL_LIBRARY=$work/target/debug/sail_library
else
    SAIL_LIBRARY=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
export SAIL_LIBRARY
refuse() {
    rc=0
    "$SAIL_LIBRARY" "$@" >"$work/output" 2>"$work/errors" || rc=$?
    test "$rc" = 1
    test ! -s "$work/output"
    grep -q 'invalid Sail build input' "$work/errors"
}
printf bad >"$work/other"
ln -s other "$work/link"
for input in other link missing; do
    refuse authenticate "$work/$input" "$work/copy"
    refuse library "$work/$input" "$work/lib"
done
test ! -e "$work/copy"
test ! -e "$work/lib"
for kind in fixed no-fold stock; do
    refuse verify "$kind" "$work/other"
    grep -q "different $kind object " "$work/errors"
done
refuse verify unknown "$work/other"
mkdir -p "$work/packet/inputs/releases"
cp "$work/other" "$work/packet/inputs/releases/sail-0.19.tbz"
objects() {
    sh "$here/../register_objects.sh" --packet "$work/packet" --arm "$work" \
        --out "$work/objects" --gmp "$work" --clang /usr/bin/false
}
if objects >"$work/report" 2>"$work/log"; then exit 1; fi
grep -q 'invalid Sail build input' "$work/log"
test ! -e "$work/objects/lib"
if objects >"$work/report" 2>"$work/log"; then exit 1; fi
echo 'Refused archive changes, missing inputs, different objects and destination reuse.'
if [ -n "${MAKOTO_SAIL019:-}" ]; then
    ln -s "$(realpath "$MAKOTO_SAIL019")" "$work/alias"
    refuse authenticate "$work/alias" "$work/copy"
    test ! -e "$work/copy"
    sh "$here/stage.sh" "$MAKOTO_SAIL019" "$work/lib" >"$work/manifest"
    test "$(shasum -a 256 "$work/manifest" | cut -d' ' -f1)" = cd79e987d31cb89ba97a65f14744a1efe8507a0eae39f4362cc82b410be18c8f
    test "$(find "$work/lib" -type f | wc -l)" -eq 123
    test -f "$work/lib/concurrency_interface/translation.sail"
    mkdir "$work/headers"
    refuse stage fixed "$work/lib" "$work/other" "$work/headers"
    for f in cJSON.h sail_config.h elf.h rts.h sail.h sail_failure.h; do
        cmp "$work/lib/$f" "$work/headers/$f"
    done
    test ! -e "$work/headers/armv9.c"
    echo 'Matched the original library manifest, 123 files and six register headers.'
fi
