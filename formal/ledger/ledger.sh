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
"${KAMOTSU:-kamotsu}" --package "$here" build >&2
ledger=$here/target/debug/proof_ledger
if [ "${1-}" = --write ]; then
    page=$root/docs/assurance-ledger.md
    tmp=$(mktemp "$page.XXXXXXXX")
    trap 'rm -f "$tmp"' EXIT
    "$ledger" "$root" --render > "$tmp"
    chmod 644 "$tmp"
    mv -f "$tmp" "$page"
fi
"$ledger" "$root"
