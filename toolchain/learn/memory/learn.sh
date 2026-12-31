#!/bin/sh
set -eu
exec sh "$(dirname "$0")/wide/learn.sh" memory "$@"
