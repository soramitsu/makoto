#!/usr/bin/env bash
set -euo pipefail
exec bash "$(dirname "$0")/echo_audit/run.sh" delivery "$@"
