#!/usr/bin/env bash
set -euo pipefail
exec bash "$(dirname "$0")/rust_sources/run.sh" selector "$@"
