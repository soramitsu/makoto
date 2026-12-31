#!/bin/sh
# Check the arm64 backend against the seed compiler.
#   sh check.sh SEED [WORK]
# At most three jobs run at a time. WORK keeps the logs and programs. By
# default it is a temporary directory that a passing run removes.
set -eu
[ "$#" -ge 1 ] || { sed -n '2,5s/^# *//p' "$0" >&2; exit 2; }
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
seed=$(CDPATH='' cd "$(dirname "$1")" && pwd -P)/$(basename "$1")
case $(uname -sm) in 'Darwin arm64') ;; *) echo 'This check needs an arm64 Mac.' >&2; exit 2 ;; esac
if [ "$#" -ge 2 ]; then
    mkdir -p "$2"
    work=$(CDPATH='' cd "$2" && pwd -P)
    # References of another version must not be used again.
    rm -rf "$work/sweep" "$work/programs" "$work/encodings" "$work/refusals" "$work/mutations" "$work"/*.log
else
    work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-arm64-check.XXXXXXXX")
fi
renice -n 10 $$ > /dev/null 2>&1 || true

sh "$here/build.sh" tool "$seed" "$work/arm64"
run() { name=$1; shift; sh "$here/tests/$name.sh" "$@" > "$work/$name.log" 2>&1; }
run sweep "$seed" "$work/arm64" "$work/sweep" & a=$!
run programs "$seed" "$work/arm64" "$work/programs" & b=$!
{ run encodings "$seed" "$work/arm64" "$work/encodings"; run refusals "$seed" "$work/arm64" "$work/refusals"; } & c=$!
status=0
for job in $a $b $c; do wait "$job" || status=1; done
[ "$status" -ne 0 ] || run mutations "$seed" "$work/mutations" "$work/sweep" "$work/programs" || status=1
for name in sweep programs encodings refusals mutations; do
    [ -f "$work/$name.log" ] || continue
    echo "== $name"
    cat "$work/$name.log"
done
[ "$status" -eq 0 ] || { echo "FAILED. The logs are in $work." >&2; exit 1; }
[ "$#" -ge 2 ] || rm -rf "$work"
echo 'The arm64 backend passes.'
