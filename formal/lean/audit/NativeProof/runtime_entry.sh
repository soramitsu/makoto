#!/usr/bin/env bash
# Compare the call of the audited checker and its limits with the entry model.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
exec bash "$here/host_call/run.sh" entry RuntimeEntrySource \
    'Matched the driver of the arithmetic checker, its limits and its verdict, and lifted a wrong step limit.' "$@"
