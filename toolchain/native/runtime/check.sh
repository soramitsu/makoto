#!/bin/sh
# Check the C runtime, linking and verification.
#   sh check.sh SEED [WORK]
# SEED is the Makoto bootstrap compiler. WORK keeps the logs and files. By
# default it is a temporary directory that a passing run removes. JOBS
# limits the parallel cases of refusals.sh (2 by default), and the other
# two suites run beside it. BACKEND names a built arm64 backend. Without it,
# the check builds one.
set -eu
[ "$#" -ge 1 ] || { sed -n '2,8s/^# *//p' "$0" >&2; exit 2; }
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
seed=$(CDPATH='' cd "$(dirname "$1")" && pwd -P)/$(basename "$1")
case $(uname -sm) in 'Darwin arm64') ;; *) echo 'This check needs an arm64 Mac.' >&2; exit 2 ;; esac
if [ "$#" -ge 2 ]; then
    mkdir -p "$2"
    work=$(CDPATH='' cd "$2" && pwd -P)
    # Files of another version must not be used again.
    rm -rf "$work/behaviour" "$work/linking" "$work/refusals" "$work"/*.log
else
    work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-runtime-check.XXXXXXXX")
fi
JOBS=${JOBS:-2}
export JOBS
renice -n 10 $$ > /dev/null 2>&1 || true

sh "$here/build.sh" "$work/runtime.o"
sh "$here/build.sh" "$work/faults.o" "$here/tests/faults.c"
cc -std=c11 -O1 -Wall -Wextra -Werror "$here/tests/tamper.c" -o "$work/tamper"
cc -c "$here/tests/program.s" -o "$work/program.o"
[ -n "${BACKEND:-}" ] || { BACKEND=$work/arm64; sh "$here/../arm64/build.sh" tool "$seed" "$BACKEND"; }
"$BACKEND" < "$here/tests/program.flow" > "$work/native.o"
# The flags keep entry.c to the sections of a program object.
cc -std=c11 -O1 -Wall -Wextra -Werror -mmacosx-version-min=14.0 -fno-builtin \
    -fno-stack-protector -fno-unwind-tables -c "$here/tests/entry.c" -o "$work/entry.o"
sh "$here/link.sh" "$work/entry.o" "$work/runtime.o" "$work/entry"
sh "$here/link.sh" "$work/entry.o" "$work/faults.o" "$work/entry-faults"
"$seed" < "$here/tests/entry.mkt" > "$work/entry.c"
cc -std=c11 -O1 -w "$work/entry.c" -o "$work/entry-seed"

run() { name=$1; shift; sh "$here/tests/$name.sh" "$@" > "$work/$name.log" 2>&1; }
run behaviour "$work/entry-seed" "$work/entry" "$work/entry-faults" "$work/behaviour" & a=$!
run linking "$work/tamper" "$work/program.o" "$work/runtime.o" "$work/linking" & b=$!
run refusals "$work/tamper" "$work/native.o" "$work/runtime.o" "$work/refusals" & c=$!
status=0
for job in $a $b $c; do wait "$job" || status=1; done
for name in behaviour linking refusals; do
    echo "== $name"
    cat "$work/$name.log"
done
[ "$status" -eq 0 ] || { echo "FAILED. The logs are in $work." >&2; exit 1; }
[ "$#" -ge 2 ] || rm -rf "$work"
echo 'The runtime, linking and verification pass.'
