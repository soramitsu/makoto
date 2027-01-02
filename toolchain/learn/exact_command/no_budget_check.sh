#!/bin/sh
# Usage: sh toolchain/learn/exact_command/no_budget_check.sh KAMOTSU
# CI runs this check through the exact part of commands-check.sh, where
# walkthrough_check.sh passes the path to the installed kamotsu executable.
# For a focused build, pass --learn PATH/TO/learn-exact instead.
#
# Section 2 of examples/learn-bigint without --max-error. The installed
# driver accepts --package. The focused learn-exact runs inside the package.
set -eu
usage() { echo "usage: no_budget_check.sh KAMOTSU | --learn LEARN_EXACT" >&2; exit 2; }
focused=no
if [ "${1:-}" = --learn ]; then focused=yes; shift; fi
[ "$#" = 1 ] || usage
case $1 in /*) program=$1 ;; *) program=$PWD/$1 ;; esac
[ -x "$program" ] || usage
root=$(CDPATH='' cd "$(dirname "$0")/../../.." && pwd -P)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/learn-no-budget.XXXXXXXX")
group=
cleanup() {
    if [ -n "$group" ]; then
        kill -KILL "-$group" 2>/dev/null || :
        wait "$group" 2>/dev/null || :
    fi
    rm -rf "$tmp"
}
trap cleanup EXIT
trap 'exit 1' HUP INT TERM
tmp=$(CDPATH='' cd "$tmp" && pwd -P)
mkdir "$tmp/home" "$tmp/work"
export LC_ALL=C HOME="$tmp/home" TMPDIR="$tmp/work" XDG_CACHE_HOME="$tmp/cache" ELAN_HOME="$tmp/no-elan"
cd "$tmp"
cp -R "$root/examples/learn-bigint" bigcost

# The limit must reach the learner, not just the program measuring it.
# Darwin has no enforced virtual-memory limit. Watch the whole process
# group and check the recorded peak too, including short-lived spikes.
case $(uname -s) in
    Darwin) measure=-l ;;
    Linux) measure=-v ;;
    *) echo "unsupported host for BigInt memory check" >&2; exit 2 ;;
esac
(
    ulimit -t 120
    if [ "$measure" = -v ]; then ulimit -v 1048576; fi
    if [ "$focused" = yes ]; then
        cd bigcost
        set -- learn --item cost::calculate --out ../learned
    else
        set -- --package bigcost learn --item cost::calculate --out learned
    fi
    exec perl -e 'setpgrp or die; exec @ARGV or die' /usr/bin/time "$measure" -o "$tmp/time" "$program" "$@"
) >out 2>err &
group=$!
while kill -0 "$group" 2>/dev/null; do
    ps -axo pgid=,rss= >processes
    used=$(awk -v g="$group" '$1 == g { kib += $2 } END { printf "%.0f\n", kib }' processes)
    if [ "$used" -gt 1048576 ]; then
        echo "BigInt fit exceeded 1 GiB ($used KiB resident)" >&2
        exit 1
    fi
    sleep 0.25
done
code=0
wait "$group" || code=$?
group=

# Compare the complete reference diagnostic. Only progress and proof-cache
# messages differ between a fresh run and a replay.
cat >expected <<'END'
error[K0603]: no model reproduces every observation exactly. The best one found is a piecewise model with 2 formulas with maximum error 973558433 on 347 inputs. To accept that error, rerun with --max-error 973870003. Restrict the inputs with --bounds or --inputs to learn a smaller domain. Nothing was written
END
sed -e '/^     Makotoc  /d' -e '/^     Kamotsu  /d' err >actual
if [ "$code" != 1 ] || [ -s out ] || [ -e learned ] || [ -L learned ] || ! diff -u expected actual; then
    echo "unexpected BigInt refusal (status $code)" >&2
    cat err out >&2
    exit 1
fi
awk '
    / maximum resident set size| peak memory footprint/ { if ($1 > bytes) bytes=$1 }
    /Maximum resident set size \(kbytes\)/ { bytes=$NF*1024 }
    / real .* user .* sys/ { user=$3; kernel=$5 }
    /User time \(seconds\)/ { user=$NF }
    /System time \(seconds\)/ { kernel=$NF }
    END {
        if (!bytes || user == "" || kernel == "") exit 1
        printf "BigInt refusal: %.2f CPU seconds, %.1f MiB peak\n", user+kernel, bytes/1048576
        if (bytes > 1073741824 || user+kernel > 120) exit 1
    }' time || { cat time >&2; exit 1; }
