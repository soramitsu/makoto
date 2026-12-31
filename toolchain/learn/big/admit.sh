#!/bin/sh
# Inspect one immutable source stream. The compiler checks every module
# before the narrower objective check. Never execute the package.
set -eu
if [ "$#" -lt 3 ] || [ "$#" -gt 4 ]; then
    echo 'usage: admit.sh DIR SOURCE_LOCK MODULE::ITEM [MODULE::GUIDE]' >&2
    exit 2
fi
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
root=$(CDPATH='' cd "$here/../../.." && pwd -P)
seed=${MAKOTO_SEED:-$root/target/toolchain/makoto-seed}
package=${MAKOTO_PACKAGE:-$root/target/toolchain/makoto-package}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-admit.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
"$package" locked "$1" "$2" > "$tmp/frame"
shift 2
"$seed" < "$tmp/frame" > /dev/null
if [ -z "${MAKOTO_LAYOUT:-}" ]; then
    MAKOTO_LAYOUT=$tmp/layout
    sh "$here/build.sh" "$seed" "$MAKOTO_LAYOUT" layout "$root/toolchain"
fi
"$MAKOTO_LAYOUT" --admit "$@" < "$tmp/frame"
