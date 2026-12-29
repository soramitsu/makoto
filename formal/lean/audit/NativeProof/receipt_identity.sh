#!/usr/bin/env bash
set -euo pipefail
exec bash "$(dirname "$0")/receipt_identity/run.sh" receipt "$@"
