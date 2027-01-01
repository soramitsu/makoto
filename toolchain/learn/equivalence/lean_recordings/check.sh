#!/bin/sh
# Replay the independent 776a4a1c0 archive against Learn's Lean translation.
# Usage: sh check.sh SEED [ENGINE from learn/compare_command/build.sh]
# This compares the questions sent to Lean. It establishes no theorem.
set -eu
[ "$#" -ge 1 ] && [ "$#" -le 2 ] || { echo 'usage: check.sh SEED [ENGINE]' >&2; exit 2; }
[ "$#" -lt 2 ] || [ -x "$2" ] || { echo "cannot run comparison engine $2" >&2; exit 2; }
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
archive=$here/../../../equivalence_lean
core=$archive/cases/core.json
answers=$archive/cases/texts.txt
tmp=$(mktemp -d "${TMPDIR:-/tmp}/learn-lean.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { echo "lean_recordings: $*" >&2; exit 1; }

sh "$here/build.sh" "$1" "$tmp/lean"
if ! "$tmp/lean" replay "$core" "$answers" > "$tmp/count"; then
    cat "$tmp/count" >&2
    fail 'a translation differs'
fi
cat "$tmp/count"
[ "$(cat "$tmp/count")" = '180 plain, 32 history, 8 refused, 0 different' ] || fail 'incomplete archive'

# Short Core fixtures exercise branches which the safety check would exclude.
[ "$(grep -c . "$archive/cases/tests.txt")" = 63 ] || fail 'missing expectations'
sh "$archive/tests.sh" "$tmp/lean"
plans=0
while read -r form left right loops verdict alignment; do
    [ "$verdict" = proved ] || continue
    case $form in text) mode=plan ;; history) mode=history-plan ;; *) fail "unknown form $form" ;; esac
    actual=$("$tmp/lean" "$mode" "$core" "cases::$left" "cases::$right" < /dev/null)
    if [ "$form" = history ]; then
        [ "$actual" = "$loops $alignment" ] || fail "alignment for $left differs"
    else
        # The plain report records only the count.
        [ "${actual%% *}" = "$loops" ] || fail "loop count for $left differs"
    fi
    plans=$((plans+1))
done < "$archive/cases/verdicts.txt"
[ "$plans" = 8 ] || fail 'missing plans'

# A changed digest, a refusal in place of text, reversed functions and a
# different refusal must each be noticed, even in an otherwise valid file.
grep '^history h_peel_a h_peel_b ' "$answers" > "$tmp/one"
grep ' unsupported loop alignment' "$answers" > "$tmp/refused"
{
    sed 's/ [^ ]*$/ 0000000000000000000000000000000000000000000000000000000000000000/' "$tmp/one"
    sed 's/ [^ ]*$/ unsupported loop alignment, incompatible layouts, or exhausted translation budget/' "$tmp/one"
    sed 's/h_peel_a h_peel_b/h_peel_b h_peel_a/' "$tmp/one"
    sed -n '1s/ unsupported .*/ could not establish full-state safety for each entry/p' "$tmp/refused"
} > "$tmp/wrong"
status=0
"$tmp/lean" replay "$core" "$tmp/wrong" > "$tmp/check" || status=$?
[ "$status" = 1 ] && [ "$(tail -n 1 "$tmp/check")" = '0 plain, 0 history, 0 refused, 4 different' ] ||
    fail 'a wrong answer was missed'
sed -n 's/BitVec.slt (0/BitVec.sle (0/p' "$archive/cases/tests.txt" > "$tmp/term"
[ -s "$tmp/term" ] || fail 'missing comparison control'
if sh "$archive/tests.sh" "$tmp/lean" "$tmp/term" > /dev/null; then fail 'a wrong comparison was missed'; fi
sed -n '1s/^history [^ ]* /history missing_pair /p' "$tmp/refused" > "$tmp/missing"
status=0
"$tmp/lean" replay "$core" "$tmp/missing" > "$tmp/check" 2> "$tmp/error" || status=$?
[ "$status" = 2 ] || fail 'a missing function passed as a refusal'

# module() returns None without a reason. Check the actual diagnostic and
# the absence of any pending report or text through lcmp_lean::generate.
if [ "$#" = 2 ]; then engine=$2
else
    sh "$here/../../compare_command/build.sh" "$1" "$tmp/production"
    engine=$tmp/production/engine
fi
[ "$(wc -l < "$tmp/refused")" -eq 8 ] || fail 'missing refusals'
while read -r form left right reason; do
    status=0
    "$engine" lean "$core" "cases::$left" "cases::$right" "$tmp/module" \
        < /dev/null > "$tmp/report" 2> "$tmp/err" || status=$?
    printf '%s\n' "$reason" > "$tmp/expected"
    if [ "$status" != 1 ] || [ -e "$tmp/module" ] || [ -s "$tmp/report" ] || ! cmp "$tmp/expected" "$tmp/err"; then
        cat "$tmp/err" >&2
        fail "wrong refusal for $form $left $right"
    fi
done < "$tmp/refused"
echo '63 expectations, 8 plans, 8 production refusal messages and 6 negative controls matched'
