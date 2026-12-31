#!/bin/sh
# Check the arm64 backend against the seed compiler.
#   sh check.sh SEED [WORK]
# JOBS limits the parallel jobs, 3 by default. WORK keeps the logs and
# programs. By default it is a temporary directory that a passing run
# removes. LAST is the number of random programs, 40 by default, and NICE
# the priority to run at, 10 by default.
set -eu
jobs=${JOBS:-3}
[ "$#" -ge 1 ] || { sed -n '2,7s/^# *//p' "$0" >&2; exit 2; }
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
seed=$(CDPATH='' cd "$(dirname "$1")" && pwd -P)/$(basename "$1")
case $(uname -sm) in 'Darwin arm64') ;; *) echo 'This check needs an arm64 Mac.' >&2; exit 2 ;; esac
if [ "$#" -ge 2 ]; then
    mkdir -p "$2"
    work=$(CDPATH='' cd "$2" && pwd -P)
    # References of another version must not be used again.
    rm -rf "$work/sweep" "$work/programs" "$work/encodings" "$work/refusals" "$work/cases" "$work/mutations" "$work"/*.log
else
    work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-arm64-check.XXXXXXXX")
fi
renice -n "${NICE:-10}" $$ > /dev/null 2>&1 || true

sh "$here/build.sh" tool "$seed" "$work/arm64"
# The checks do not depend on each other. The mutations use the references
# of the first two.
status=0
export here seed work
echo sweep programs cases encodings refusals |
    xargs -P "$jobs" -n 1 sh -c 'sh "$here/tests/$0.sh" "$seed" "$work/arm64" "$work/$0" > "$work/$0.log" 2>&1' || status=1
[ "$status" -ne 0 ] || JOBS=$jobs sh "$here/tests/mutations.sh" "$seed" "$work/mutations" "$work/sweep" "$work/programs" > "$work/mutations.log" 2>&1 || status=1
for name in sweep programs cases encodings refusals mutations; do
    [ -f "$work/$name.log" ] || continue
    echo "== $name"
    cat "$work/$name.log"
done
[ "$status" -eq 0 ] || { echo "FAILED. The logs are in $work." >&2; exit 1; }
[ "$#" -ge 2 ] || rm -rf "$work"
echo 'The arm64 backend passes.'
