#!/usr/bin/env bash
set -euo pipefail
exec bash "$(dirname "$0")/lowering.sh" selector_dispatch "$@"
