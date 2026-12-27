#!/bin/sh
set -eu
root=$(CDPATH='' cd "$(dirname "$0")/../.." && pwd -P)
name="predicate-tree"
. "$root/examples/learn-fold/bench/run.sh"
