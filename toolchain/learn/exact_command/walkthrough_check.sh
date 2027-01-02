#!/bin/sh
# Run the complete sequence as it appears in the example. The first block
# copies the package into TMPDIR, including its observation file.
set -eu
[ "$#" = 2 ] || { echo "usage: walkthrough_check.sh SEED KAMOTSU" >&2; exit 2; }
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
case "$1" in /*) MAKOTO_SEED=$1 ;; *) MAKOTO_SEED=$PWD/$1 ;; esac
bin=$(CDPATH='' cd "$(dirname "$2")" && pwd -P)
test "$(basename "$2")" = kamotsu && test -x "$bin/kamotsu" || exit 2
tmp=$(mktemp -d "${TMPDIR:-/tmp}/learn-bigint.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
tmp=$(CDPATH='' cd "$tmp" && pwd -P)
mkdir "$tmp/home" "$tmp/work"
export MAKOTO_SEED LC_ALL=C HOME="$tmp/home" TMPDIR="$tmp/work" XDG_CACHE_HOME="$tmp/cache" ELAN_HOME="$tmp/no-elan"
cd "$here/../../.."
readme=examples/learn-bigint/README.md
blocks() {
    awk -v opening='```'"$1" '
        $0 == opening { inside=1; next }
        $0 == "```" { inside=0; next }
        inside { print }
        END { if (inside) exit 1 }' "$readme"
}
blocks sh > "$tmp/session"
blocks text > "$tmp/shown"
test -s "$tmp/session" && test -s "$tmp/shown" || exit 1
sh "$here/no_budget_check.sh" "$bin/kamotsu"
PATH="$bin:$PATH" sh -e "$tmp/session" > "$tmp/out" 2> "$tmp/err" ||
    { tail -10 "$tmp/out" >&2; tail -10 "$tmp/err" >&2; exit 1; }
while IFS= read -r line; do
    grep -Fq -- "${line% ...}" "$tmp/out" || { echo "missing output: $line" >&2; exit 1; }
done < "$tmp/shown"
grep -Fq 'error    6963720' "$tmp/out"
grep -Fq 'error    6978850' "$tmp/out"
[ "$(grep -Fc 'after 3 evaluations (target)' "$tmp/out")" = 2 ]
grep -Fq 'after 3 new evaluations and 8 saved (target)' "$tmp/out"
echo 'BigInt walkthrough passed'
