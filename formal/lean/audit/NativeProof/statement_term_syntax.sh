#!/usr/bin/env bash
set -euo pipefail
exec bash "$(dirname "$0")/lowering.sh" statement_term_syntax "$@"
