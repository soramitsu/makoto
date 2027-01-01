#!/bin/sh
# Build `kamotsu learn` with only the exact models of an existing module and
# the evaluation of what it writes.
#   package_build.sh COMPILER NEW_DIRECTORY STAGES
# STAGES has the programs that `kamotsu` starts, libexec/makoto of an
# installation. NEW_DIRECTORY gets bin/learn-exact and a copy of them.
set -eu
if [ "$#" != 3 ]; then echo "usage: package_build.sh COMPILER NEW_DIRECTORY STAGES" >&2; exit 2; fi
root=$(CDPATH='' cd "$(dirname "$0")/../../.." && pwd -P)
compiler=$(CDPATH='' cd "$(dirname "$1")" && pwd -P)/$(basename "$1")
stages=$(CDPATH='' cd "$3" && pwd -P)
mkdir "$2"
out=$(CDPATH='' cd "$2" && pwd -P)
cd "$root"
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-exact.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
# The modules of the complete program before its other learners. They come from
# its own build script, so there is no second list to keep.
list=$(sed -n '/^std=/,/ lex_standalone$/p' toolchain/commands/build.sh)
case $list in
    'std='*'add driver dr_ table '*lex_standalone) ;;
    *) echo "package_build.sh: toolchain/commands/build.sh has another form" >&2; exit 1 ;;
esac
eval "$list"
add interp int_ normal model
add learn/compare_command lcmp_ model
add learn/exact '' lex_signature lex_decl refine lex_draw lex_anchors lex_oracle lex_collect lex_queries \
    lex_adaptive
add learn/exact_command lexisting_ tree draft samples proof trial report command
hash() { if command -v sha256sum >/dev/null 2>&1; then sha256sum < "$1"; else shasum -a 256 < "$1"; fi | cut -c1-64; }
main=toolchain/learn/exact_command/package_main.mkt
mkdir "$out/bin" "$out/libexec"
cp -R "$stages" "$out/libexec/makoto"
for path in "$out/libexec/makoto"/*; do echo "${path##*/} $(hash "$path")"; done > "$tmp/stages"
sh toolchain/recipe/archive.sh "$tmp/archive" --stages "$tmp/stages" "$main"
# The module names have no spaces.
# shellcheck disable=SC2086
sh toolchain/build-tool.sh "$compiler" "$main" "$out/bin/learn-exact" --embed "$tmp/archive" \
    --std "$std byte_pool" -- $modules
