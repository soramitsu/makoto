#!/bin/sh
set -eu
exec sh "$(dirname "$0")/../learn-function-table/bench/run.sh" periodic "$@"
