#!/bin/sh
# Build tokio's conformance programs and run them against their peers.
#
# usage: run.sh
#
# BIN names the directory with makoto-package, makoto-checked and makoto-seed
# (target/toolchain). CHECKED=1 checks contracts while the programs run and
# SANITIZE=1 adds the address and undefined behavior sanitizers. PROGRAMS names a
# directory with earlier builds of names, tls and peer. ECHO names a build of
# echo/, which the self-hosted compiler refuses. Without it that part does not
# run and the script says so.
#
# On the current sources the script exits 1. One TLS case fails,
# "tls_server_no_client_auth: s_client without cert", because that call always
# returns -EINVAL. See Conformance in NOTES.md.
set -eu
if [ "$#" -ne 0 ]; then
    echo "usage: $0" >&2
    exit 2
fi
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
bin=${BIN:-"$here/../../../target/toolchain"}
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-tokio.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM

programs=${PROGRAMS:-$work}
if [ -z "${PROGRAMS:-}" ]; then
    mode=plain
    [ "${CHECKED:-0}" != 1 ] || mode=checked
    BIN=$bin SANITIZE=0 sh "$here/build.sh" plain "$here/peer" "$work/peer"
    BIN=$bin sh "$here/build.sh" "$mode" "$here/names" "$work/names"
    BIN=$bin sh "$here/build.sh" "$mode" "$here/tls" "$work/tls"
fi
for name in peer names tls; do
    if [ ! -x "$programs/$name" ]; then
        echo "$0: $programs has no program $name" >&2
        exit 1
    fi
done
failed=
sh "$here/names_corpus.sh" "$programs/names" "$programs/peer" || failed=" names"
if ! sh "$here/make_certs.sh" "$work/certs" > "$work/log" 2>&1; then
    cat "$work/log" >&2
    exit 1
fi
sh "$here/tls_matrix.sh" "$programs/tls" "$programs/peer" "$work/certs" || failed="$failed TLS"
if [ -n "${ECHO:-}" ]; then
    sh "$here/echo_clients.sh" "$ECHO" "$programs/peer" || failed="$failed echo"
    echo "sync/ did not run."
else
    echo "echo/ and sync/ did not run."
fi
if [ -n "$failed" ]; then
    echo "$0: failed:$failed" >&2
    exit 1
fi
echo "All other runs passed."
