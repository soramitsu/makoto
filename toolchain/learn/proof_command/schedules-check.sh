#!/bin/sh
# Exercise the interpreter independently of the comparison engine. MAKOTOC
# is the focused front end from toolchain/front/check.sh with emit-core --std.
set -eu
[ "$#" -eq 2 ] || { echo 'usage: schedules-check.sh SEED MAKOTOC' >&2; exit 2; }
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/learn-schedules.XXXXXXXX")
tmp=$(CDPATH='' cd "$tmp" && pwd -P)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
export TMPDIR="$tmp" XDG_CACHE_HOME="$tmp/cache"
sh "$here/core-build.sh" "$1" "$here/lproof_schedules.mkt" "$tmp/run"
front=$2
set -- success success0 success1 success2 hidden0 hidden1 hidden2 hidden3 \
    elided spent another retry earlier earlier_changed
sh "$here/fixtures.sh" "$tmp" "$front" "$@"
for name do "$tmp/run" "$name" "$tmp/$name.core"; done

# Each changed candidate already ran above. Here its result must fail
# the original expectations, including the partial vector on failure.
reject() {
    status=0
    "$tmp/run" "$1" "$tmp/$2.core" 2>"$tmp/error" || status=$?
    [ "$status" -eq 1 ] && [ "$(cat "$tmp/error")" = "allocation schedule replay failed for $1" ] ||
        { echo "missed the change from $1 to $2" >&2; exit 1; }
}
reject success success1
reject earlier earlier_changed
printf '{' > "$tmp/truncated.core"
status=0
"$tmp/run" success "$tmp/truncated.core" > "$tmp/out" 2> "$tmp/error" || status=$?
[ "$status" -eq 1 ] && [ ! -s "$tmp/out" ] || { echo 'accepted truncated Core' >&2; exit 1; }
echo "$# allocation schedule pairs passed, two changed candidates and truncated Core rejected"
