#!/bin/sh
# Build the self-hosted programs that the library studies and the service
# checks start, from the stored compiler alone.
#   self-hosted-tools.sh NEW_DIRECTORY
# NEW_DIRECTORY receives makoto-seed, makoto-package and makoto-checked.
# toolchain/bootstrap.sh builds the same three together with the verifier and
# compares two generations. This script leaves both out, so it takes minutes
# in place of hours. CC selects the C compiler.
set -eu
[ "$#" = 1 ] || { echo "usage: self-hosted-tools.sh NEW_DIRECTORY" >&2; exit 2; }
root=$(CDPATH='' cd "$(dirname "$0")/.." && pwd -P)
case $1 in /*) out=$1 ;; *) out=$PWD/$1 ;; esac
[ ! -e "$out" ] && [ ! -L "$out" ] || { echo "refusing to replace $out" >&2; exit 1; }
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-self-hosted.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
mkdir "$work/tools"
gzip -dc "$root/toolchain/seed.c.gz" >"$work/seed.c"
if command -v sha256sum >/dev/null 2>&1; then digest=$(sha256sum <"$work/seed.c")
else digest=$(shasum -a 256 <"$work/seed.c"); fi
if [ "${digest%% *}" != "$(cat "$root/toolchain/seed.sha256")" ]; then
    echo 'Bootstrap snapshot digest mismatch.' >&2
    exit 1
fi
"${CC:-cc}" -std=c11 -O2 -Werror=return-type "$work/seed.c" -o "$work/tools/makoto-seed"
sh "$root/formal/native/toolchain.sh" --prepare "$work/tools/makoto-seed" "$work/tools/makoto-package"
# The checked compiler is the same package with another entry point, as in
# toolchain/tools.sh.
mkdir "$work/checked"
cp -R "$root/toolchain/src" "$root/toolchain/Kamotsu.toml" "$work/checked/"
sed 's/::compile;/::compile_checked;/;s/return compile(/return compile_checked(/' \
    "$root/toolchain/src/main.mkt" >"$work/checked/src/main.mkt"
if cmp -s "$root/toolchain/src/main.mkt" "$work/checked/src/main.mkt"; then
    echo 'toolchain/src/main.mkt no longer has the entry point compile' >&2
    exit 1
fi
sh "$root/formal/native/toolchain.sh" --ordinary "$work/tools/makoto-package" "$work/checked" "$work/tools/makoto-checked"
mkdir -p "$(dirname "$out")"
mv "$work/tools" "$out"
