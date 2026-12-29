#!/usr/bin/env bash
set -euo pipefail
exec bash "$(dirname "$0")/statement_operands.sh" --text "$@"
