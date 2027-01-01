#!/bin/sh
# Compile an emitted reconciliation library with the archived kernel flags.
# usage: kernel.sh [--second] KERNEL.c OUT.o [C compiler flag...]
# --second renames the exports, so that two kernels fit in one program.
set -eu
usage() { sed -n '3s/^# //p' "$0" >&2; exit 2; }
second=
if [ "${1:-}" = --second ]; then second=1; shift; fi
[ "$#" -ge 2 ] || usage
source=$1
out=$2
shift 2
[ -f "$source" ] || usage
if [ -e "$out" ] || [ -L "$out" ]; then echo "$out already exists" >&2; exit 2; fi
if [ -n "$second" ]; then
    prefix=makoto_23niue_fee_reconciliation_14reconciliation_
    for name in record_one record_batch report_period close_period lifetime_valid \
        maintenance_window_ok payment_window_ok; do
        set -- "$@" "-D$prefix$name=second_$prefix$name"
    done
fi
# shellcheck disable=SC2086
${CC:-cc} -std=c11 -O3 -fwrapv -fno-strict-aliasing -fno-builtin "$@" -c "$source" -o "$out"
