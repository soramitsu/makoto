#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd -P)
set -- "$here" "$@"
. "$here/../learn-graph/bench/run.sh"
