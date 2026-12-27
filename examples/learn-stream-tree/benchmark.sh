#!/bin/sh
set -eu
root=$(CDPATH='' cd "$(dirname "$0")/../.." && pwd -P)
name="stream-tree"
. "$root/examples/learn-fold/bench/run.sh"
