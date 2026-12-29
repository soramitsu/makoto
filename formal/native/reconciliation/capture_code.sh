#!/usr/bin/env bash
set -euo pipefail
exec bash "$(dirname "$0")/measured_image.sh" capture "$@"
