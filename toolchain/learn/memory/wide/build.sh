#!/bin/sh
# Prepare the signature linker and the self-contained learner it links.
set -eu
seed=$1
out=$2
architecture=${3:-memory}
case $architecture in
    memory) modules='model cache dictionary regions memory pack projections' ;;
    bit-tree) modules='forest' ;;
    discover) modules='forest support factor graph' ;;
    representation) modules='model probes places expansion' ;;
    *) exit 2 ;;
esac
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
root=$(CDPATH='' cd "$here/../../../.." && pwd -P)
mkdir "$out"
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-memory-tools.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
mkdir "$tmp/src"
for name in modules symbols tokens number emit lex; do
    cp "$root/toolchain/src/$name.mkt" "$root/toolchain/src/$name.spec.mkt" "$tmp/src/"
done
cp "$here/link.mkt" "$here/columns.mkt" "$tmp/src/"
cp "$root/toolchain/tools/manifest.mkt" "$root/toolchain/tools/manifest.spec.mkt" "$tmp/src/"
sh "$root/toolchain/maintainer/reference-input.sh" "$tmp/src/link.mkt" "$tmp/link" \
    bytes hex little_endian json byte_writer fs -- columns modules symbols tokens number emit lex manifest > "$tmp/link.mkt"
"$seed" < "$tmp/link.mkt" > "$tmp/link.c"
set --
if [ "${SANITIZE:-0}" = 1 ]; then set -- -fsanitize=address,undefined -fno-sanitize-recover=all; fi
"${CC:-cc}" -std=c11 -O2 -fwrapv -fno-strict-aliasing -Werror=return-type \
    -Werror=incompatible-pointer-types "$@" "$tmp/link.c" -o "$out/link"

# The package can itself have a model module or import bytes. Give every
# helper a private module name before the two framed inputs are joined.
{
    for module in $modules; do printf 'mod %s;\n' "$module"; done
    cat "$here/driver.mkt"
} > "$tmp/src/driver.mkt"
names=$(sed -n 's/^mod \([a-z_]*\);$/\1/p' "$tmp/src/driver.mkt")
{
    echo 's/__std_/mw_std_/g'
    for name in $names; do
        case "$architecture/$name" in
            */oracle|*/data|*/paths|memory/adapter|memory/projections) src=$here ;;
            */forest|bit-tree/adapter|bit-tree/render|bit-tree/report) src=$here/../../bit_tree ;;
            discover/support|discover/factor|discover/graph|discover/adapter|discover/render|discover/report) src=$here/../../discover ;;
            representation/model|representation/probes|representation/places|representation/expansion|representation/adapter|representation/render|representation/report) src=$here/../../representation ;;
            *) src=$here/.. ;;
        esac
        cp "$src/$name.mkt" "$tmp/src/"
        printf 's/^mod %s;$/mod mw_%s;/\n' "$name" "$name"
        printf 's/^\\(#[a-z]* \\)%s$/\\1mw_%s/\n' "$name" "$name"
        printf 's/^%s::/mw_%s::/\n' "$name" "$name"
        printf 's/\\([^A-Za-z0-9_:]\\)%s::/\\1mw_%s::/g\n' "$name" "$name"
    done
} > "$tmp/names"
# shellcheck disable=SC2086
sh "$root/toolchain/maintainer/reference-input.sh" "$tmp/src/driver.mkt" "$tmp/run" \
    bytes utf8 json_string json hex little_endian byte_writer decimal sha256 -- $names > "$tmp/input"
sed -f "$tmp/names" "$tmp/input" > "$out/runner"
printf '%s\n' "$architecture" > "$out/architecture"
