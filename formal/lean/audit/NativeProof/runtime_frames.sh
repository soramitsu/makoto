#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
exec bash "$here/runtime_frames/driver.sh" frames "$@"
