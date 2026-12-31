#!/bin/sh
set -eu
exec sh "$(dirname "$0")/../memory/wide/learn.sh" representation "$@"
