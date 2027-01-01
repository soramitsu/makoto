#!/bin/sh
# Run one Makoto checker of the Windows audits and print its answer.
# KAMOTSU builds the package and checks its obligations. Without it the
# self-hosted driver builds it on a POSIX system and checks nothing.
# MAKOTO_<PACKAGE> selects a prebuilt checker. A checker that
# fails or prints nothing leaves no answer.
set -eu
win=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
. "$win/host/common.sh"
# shellcheck disable=SC2034
usage="usage: $program PACKAGE [ARGUMENT...]"
[ "$#" -gt 0 ] || refuse_usage 'the following arguments are required: PACKAGE'
case $1 in *[!a-z_]*|'') refuse_usage "argument PACKAGE: invalid choice: '$1'" ;; esac
[ -f "$win/$1/Kamotsu.toml" ] || refuse_usage "argument PACKAGE: invalid choice: '$1'"
check "$work/answer" "$@"
cat "$work/answer"
finished=yes
