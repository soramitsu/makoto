#!/bin/sh
# Make the server of mode 4, over actix_web, from server/actix.mkt.
#
# usage: actix.sh LIBRARIES
#
# LIBRARIES is a copy of the directory `libraries`. The script changes the package
# websocket/conformance/server in the copy: the part of main.mkt that serves modes
# 0 to 3 gives way to actix.mkt, and actix_web becomes a dependency. The native
# kamotsu can then build the package. NOTES.md says why it needs that compiler.
set -eu
if [ "$#" -ne 1 ]; then
    echo "usage: $0 LIBRARIES" >&2
    exit 2
fi
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
if [ ! -f "$1/websocket/conformance/server/actix.mkt" ] || [ ! -d "$1/actix_web" ]; then
    echo "$0: $1 is not a copy of libraries, or it was changed before" >&2
    exit 1
fi
server=$(CDPATH='' cd "$1/websocket/conformance/server" && pwd -P)
if [ "$server" = "$here/server" ]; then
    echo "$0: LIBRARIES must be a copy" >&2
    exit 1
fi
mark='// The server of modes 0 to 3. actix.sh replaces the rest of the file.'
if [ "$(grep -cxF "$mark" "$server/src/main.mkt")" != 1 ]; then
    echo "$0: main.mkt has no line that ends the shared part" >&2
    exit 1
fi
{
    grep '^use ' "$server/actix.mkt"
    awk -v mark="$mark" '$0 == mark { exit } $0 != "use ws_io::server_handshake;"' "$server/src/main.mkt"
    grep -v '^use ' "$server/actix.mkt"
} > "$server/main.new"
awk '{ print } $0 == "[dependencies]" { print "actix_web = { path = \"../../../actix_web\" }" }' \
    "$server/Kamotsu.toml" > "$server/manifest.new"
mv "$server/main.new" "$server/src/main.mkt"
mv "$server/manifest.new" "$server/Kamotsu.toml"
rm "$server/actix.mkt"
