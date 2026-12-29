#!/bin/sh
# Bind the native CRC64 recurrence to the selected package's Ukehi definitions.
set -eu
usage() {
    echo "usage: $0 [--package NORITO_DIRECTORY] [--retain-definitions FILE]"
    exit "$1"
}
root=$(CDPATH='' cd "$(dirname "$0")/../.." && pwd -P)
norito=$root/libraries/norito
retain=''
while [ "$#" -gt 0 ]; do
    case $1 in
        -h|--help) usage 0 ;;
        --package) norito=${2:?missing Norito package} ;;
        --retain-definitions) retain=${2:?missing destination file} ;;
        *) usage 2 >&2 ;;
    esac
    shift 2
done
. "$root/formal/lean/audit/Norito/checksum/run.sh"
checksum_build
checksum_prepare Makoto.Proof.Seq Makoto.Proof.Termination
{
    checksum_definitions "$norito"
    checksum_module Crc64Contract
    checksum_replay Crc64Contract
} >&2
checksum_read definitions "$defs" > "$work/report"
if [ -n "$retain" ]; then
    cp "$defs" "$retain"
fi
cat "$work/report"
