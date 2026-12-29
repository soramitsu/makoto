#!/bin/sh
set -eu
exec sh "$(dirname "$0")/../learn/bench/run.sh" learn-general "$@"
