#!/usr/bin/env bash
# Lift the other word operations of the production interpreter.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
exec bash "$here/host_call/run.sh" bits HostBitsSource \
    'Matched division, shifts, masks and casts of words, and lifted a reversed shift. HostWord.lean proves them equal to the word model.' "$@"
