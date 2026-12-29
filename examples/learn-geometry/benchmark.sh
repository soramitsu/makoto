#!/bin/sh
set -eu
exec sh "$(dirname "$0")/../learn-geometry/bench/run.sh" geometry "$@"
