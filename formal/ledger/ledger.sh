#!/bin/sh
# Only replace the generated page after validation and rendering succeed.
set -eu
usage() {
    echo "usage: $0 [--write]"
    exit "$1"
}
[ "$#" -le 1 ] || usage 2 >&2
case ${1-} in
    -h|--help) usage 0 ;;
    ''|--write) ;;
    *) usage 2 >&2 ;;
esac
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
root=$(CDPATH='' cd "$here/../.." && pwd -P)
bin=${BIN:-$root/target/toolchain}
if [ ! -x "$bin/makoto-package" ]; then
    echo 'Build the Makoto tools with sh toolchain/bootstrap.sh --snapshot first.' >&2
    exit 1
fi
ledger=$here/target/debug/proof_ledger
mkdir -p "$here/target/debug"
(
    work=$(mktemp -d "$here/target/debug/ledger.XXXXXXXX")
    trap 'rm -rf "$work"' EXIT
    trap 'exit 1' HUP INT TERM
    "$bin/makoto-package" lock "$here" > "$work/source.lock"
    "$bin/makoto-package" build-locked "$here" "$work/source.lock" > "$work/ledger.c"
    "${CC:-cc}" -std=c11 -O2 -Werror=return-type "$work/ledger.c" -o "$work/proof_ledger"
    mv -f "$work/proof_ledger" "$ledger"
)
if [ "${1-}" = --write ]; then
    page=$root/docs/assurance-ledger.md
    tmp=$(mktemp "$page.XXXXXXXX")
    trap 'rm -f "$tmp"' EXIT
    "$ledger" "$root" --render > "$tmp"
    chmod 644 "$tmp"
    mv -f "$tmp" "$page"
fi
"$ledger" "$root"
