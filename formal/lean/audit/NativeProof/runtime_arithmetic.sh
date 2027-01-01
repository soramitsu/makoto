#!/usr/bin/env bash
# Lift the word arithmetic of the production interpreter.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
exec bash "$here/host_call/run.sh" word HostWordSource \
    'Matched word arithmetic and comparisons, and lifted a wrong sum. HostWord.lean proves them equal to the word model.' "$@"
