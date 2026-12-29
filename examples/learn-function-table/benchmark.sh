#!/bin/sh
set -eu
exec sh "$(dirname "$0")/bench/run.sh" table "$@"
