#!/bin/sh
# Summarize the coverage of a host migration trial, separating local and linked
# proofs.
#   report.sh TRIALS EXPORT [--closed-tests] [--module NAME]...
#       [--previous REPORT [--open-changes NEW_FILE]]
#       [--shared-with EXPORT]... [--require-complete]
# TRIALS is the program of trials.sh. EXPORT holds the linked packages and their
# coverage.json. trials.mkt describes the options.
set -eu
[ "$#" -ge 2 ] || { sed -n '4,6s/^#   /usage: /p' "$0" >&2; exit 2; }
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
trials=$1
shift
exec "$trials" report "$here" "$@"
