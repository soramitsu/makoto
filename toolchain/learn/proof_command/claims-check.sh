#!/bin/sh
# Check bound proofs and expected refusal reasons. Optional names select all
# revisions of those fixtures, including the corresponding negative cases.
set -eu
[ "$#" -ge 2 ] || { echo "usage: claims-check.sh SEED MAKOTOC [CASE ...]" >&2; exit 2; }
seed=$1 front=$2
shift 2
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-claims.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
sh "$here/claims-build.sh" "$seed" "$tmp/program" "$tmp/tests"
"$tmp/tests"
sh "$here/fixtures.sh" "$tmp" "$front" --claims "$@"
if [ "$#" -eq 0 ]; then
    # Check the checker on a valid comparison with a changed expectation.
    at=$(awk '$2 == "vector_identity" {print $1; exit}' "$tmp/list")
    status=0
    "$tmp/program" "$tmp/$at.core" vector_identity auto main::exact main::preview ok +method=wrong > "$tmp/out" 2> "$tmp/err" || status=$?
    [ "$status" -eq 1 ] && [ ! -s "$tmp/out" ] && grep -q 'different proof field method=wrong' "$tmp/err" ||
        { echo "failed to detect a changed proof method" >&2; exit 1; }
fi
accepted=0 refused=0 failed=0
while read -r at name mode a b verdict rest; do
    status=0
    "$tmp/program" "$tmp/$at.core" "$name" "$mode" "main::$a" "main::$b" "$verdict" "+$rest" \
        </dev/null > "$tmp/out" 2> "$tmp/err" || status=$?
    if [ "$status" -ne 0 ] || [ -s "$tmp/out" ] || [ -s "$tmp/err" ]; then
        echo "$name ($at) $mode $a $b, expected $verdict $rest, status $status" >&2
        cat "$tmp/out" "$tmp/err" >&2
        failed=$((failed+1))
    elif [ "$verdict" = no ]; then
        refused=$((refused+1))
    else
        accepted=$((accepted+1))
    fi
done < "$tmp/list"
echo "Proof comparisons passed for $accepted proofs and $refused refusals, $failed failures"
if [ "$#" -eq 0 ]; then
    [ "$((accepted+refused))" -ge 238 ] || { echo 'incomplete proof fixture coverage' >&2; exit 1; }
fi
test "$failed" -eq 0
