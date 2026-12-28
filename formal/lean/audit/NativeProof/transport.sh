#!/usr/bin/env bash
# Run in the disposable proof directory containing the raw capture files.
set -euo pipefail
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
if (( $# > 1 )) || [[ -n ${1-} && ${1-} != --payload ]]; then
    echo "usage: $0 [--payload]" >&2
    exit 2
fi
if [[ -z ${OBSERVER_LOGS:-} ]]; then
    tmp=$(mktemp -d "${TMPDIR:-/tmp}/observer-logs.XXXXXXXX")
    trap 'rm -rf "$tmp"' EXIT
    trap 'exit 1' INT TERM HUP
    cp -R "$here/transport/Kamotsu.toml" "$here/transport/src" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    OBSERVER_LOGS="$tmp/target/debug/observer_logs"
fi
if [[ ${1-} == --payload ]]; then
    cp "$here"/Payload{Fixture,Replay,Ledger}.lean.inc .
else
    ln -s "$here/transport/templates" templates
fi
"$OBSERVER_LOGS" "$@"
