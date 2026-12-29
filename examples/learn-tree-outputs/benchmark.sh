#!/bin/sh
set -eu
root=$(CDPATH='' cd "$(dirname "$0")/../.." && pwd -P)
name="tree-outputs"
. "$root/examples/learn-fold/bench/run.sh"
