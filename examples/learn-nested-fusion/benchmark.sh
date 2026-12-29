#!/bin/sh
set -eu
origin=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
. "$origin/../learn-sequence-graph/bench/run.sh"
