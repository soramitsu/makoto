#!/bin/sh
# Check the Lean text of comparisons against recorded answers of Rust.
#   check.sh [COMPILER]        (default target/toolchain/makoto-seed)
#   LEAN=DIRECTORY check.sh COMPILER
#                              also lets the pinned Lean 4.30.0 in this
#                              directory answer the texts of verdicts.txt
#
# cases/*.mkt is the package and core.json its Core. The answers are those
# of the Rust kamotsu of revision 776a4a1c0 for `learn --compare
# --equivalence lean-full-state`, each for a package with one pair. The
# numbers of functions are in a text. The helpers stand in the module `aid`
# before the pairs, so they have the same numbers in both packages.
#   texts.txt     FORM LEFT RIGHT ANSWER. FORM is `text` or `history`. The
#                 answer is the SHA-256 digest of Rust's text, or Rust's
#                 message where it has no text.
#   verdicts.txt  FORM LEFT RIGHT LOOPS VERDICT ALIGNMENT from the
#                 certificates of Rust, or from what it said when Lean did
#                 not accept the text.
#                 Rejected are h_other and h_wrong, whose functions differ,
#                 and l_signed, where Lean does not find the proof about
#                 two equal functions. A rejection is no counterexample.
#   tests.txt     what Rust's own tests expect (tests.sh)
#   constructs.txt
#                 what a text can contain, and what each line of the
#                 generator was compared with
# Rust also refuses functions that it cannot prove safe. It does so before
# it makes a text, so those pairs are not here.
set -eu
root=$(CDPATH='' cd "$(dirname "$0")/../.." && pwd -P)
cd "$root"
compiler=${1:-target/toolchain/makoto-seed}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/equivalence-lean.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { echo "equivalence_lean/check.sh: $*" >&2; exit 1; }
here=toolchain/equivalence_lean
core=$here/cases/core.json
sh $here/build.sh "$compiler" "$tmp/lean"

# The fixed parts are the files that Rust includes.
rust=crates/makoto-core/src/equivalence/lean
"$tmp/lean" semantics < /dev/null | cmp - $rust/Semantics.lean || fail "Semantics.lean differs"
"$tmp/lean" alignment < /dev/null | cmp - $rust/Alignment.lean || fail "Alignment.lean differs"

# Every answer in the file $1 that differs from ours. The texts that are
# the same are added to the file $2.
texts() {
    while read -r form left right answer; do
        if "$tmp/lean" "$form" $core "cases::$left" "cases::$right" > "$tmp/text" 2> "$tmp/words" < /dev/null; then
            ours=$(shasum -a 256 < "$tmp/text" | cut -d' ' -f1)
        elif [ -s "$tmp/text" ]; then ours="a part of a text"
        else ours=$(head -n 1 "$tmp/words"); fi
        if [ "$ours" = "$answer" ]; then cat "$tmp/text" >> "$2"; else echo "$form $left $right $ours"; fi
    done < "$1"
}
: > "$tmp/same"
texts $here/cases/texts.txt "$tmp/same" > "$tmp/differ"
if [ -s "$tmp/differ" ]; then cat "$tmp/differ" >&2; fail "texts differ from those of Rust"; fi
for form in text history; do
    grep -q "^$form .* [0-9a-f]\{64\}\$" $here/cases/texts.txt || fail "no $form is compared"
done
grep -q " unsupported loop alignment" $here/cases/texts.txt || fail "no refusal is compared"

# The test notices a wrong answer: another digest, a refusal where Rust has
# a text, the text of the other direction, and another reason.
grep "^history h_peel_a h_peel_b " $here/cases/texts.txt > "$tmp/one"
grep " unsupported loop alignment" $here/cases/texts.txt | head -n 1 > "$tmp/none"
[ -s "$tmp/one" ] || fail "the control pair is missing"
{
    sed 's/ [^ ]*$/ 0000000000000000000000000000000000000000000000000000000000000000/' "$tmp/one"
    sed 's/ [^ ]*$/ unsupported loop alignment/' "$tmp/one"
    sed 's/h_peel_a h_peel_b/h_peel_b h_peel_a/' "$tmp/one"
    sed 's/ unsupported .*/ could not establish full-state safety for each entry/' "$tmp/none"
} > "$tmp/wrong"
: > "$tmp/unused"
texts "$tmp/wrong" "$tmp/unused" > "$tmp/noticed"
[ "$(wc -l < "$tmp/noticed")" -eq 4 ] || fail "a wrong answer was not noticed"

# What the tests of Rust expect, and that a wrong expectation is noticed.
sh $here/tests.sh "$tmp/lean" || fail "an expectation of a Rust test is not met"
sed -n 's/BitVec.slt (0/BitVec.sle (0/p' $here/cases/tests.txt > "$tmp/wrong"
[ -s "$tmp/wrong" ] || fail "the control expectation is missing"
if sh $here/tests.sh "$tmp/lean" "$tmp/wrong" > /dev/null; then fail "a wrong expectation was not noticed"; fi

# What was compared, construct by construct. `text`: it occurs in a text
# that is byte for byte Rust's. `string`: only a test of Rust names it.
# `none`: nothing was compared, so this line of the generator is only read.
tab=$(printf '\t')
: > "$tmp/found"
while IFS="$tab" read -r kind name pattern; do
    found=none
    if grep -qE -e "$pattern" "$tmp/same"; then found=text
    elif cut -f7 $here/cases/tests.txt | grep -qE -e "$pattern"; then found=string; fi
    [ "$found" = "$kind" ] || fail "$name: constructs.txt says $kind, but it is $found"
    echo "$kind $name" >> "$tmp/found"
done < $here/cases/constructs.txt
echo "compared in whole texts: $(grep -c '^text ' "$tmp/found") constructs"
sed -n 's/^string /only a string of a Rust test: /p; s/^none /WITHOUT A REFERENCE, NOT COMPARED: /p' "$tmp/found"
# Rust refuses such functions before it asks for a text, so there is no
# answer of Rust about these refusals of the generator.
echo "WITHOUT A REFERENCE, NOT COMPARED: refusals of moved values, byte strings, big integers, function values, ghost parameters, and of types that are not Copy or have no term"
echo "NOT PART OF THIS FOLDER, NOT COMPARED: Rust's own refusals before the text (safety, signature)"

# What a report says about the plan.
while read -r form left right loops verdict alignment; do
    [ "$verdict" = proved ] || continue
    case $form in text) mode=plan ;; *) mode=history-plan ;; esac
    ours=$("$tmp/lean" $mode $core "cases::$left" "cases::$right" < /dev/null) || fail "no plan for $left"
    # A plain report has only the number of loops.
    [ "$form" = history ] || ours="${ours%% *} $alignment"
    [ "$ours" = "$loops $alignment" ] || fail "plan of $left: $ours"
done < $here/cases/verdicts.txt

if [ -n "${LEAN:-}" ]; then
    sh $here/build-replay.sh "$compiler" "$tmp/replay" "$tmp/replay-tests"
    "$tmp/replay-tests"
    # ask NAME STATUS WORDS: the answer about $tmp/text.lean
    ask() {
        status=0
        "$tmp/replay" "$LEAN" "$tmp/text.lean" > "$tmp/said" < /dev/null || status=$?
        if [ "$status" != "$2" ] || ! grep -qF -e "$3" "$tmp/said"; then
            cat "$tmp/said" >&2
            fail "Lean about $1: status $status, not $2 with '$3'"
        fi
    }
    grep -q ' rejected ' $here/cases/verdicts.txt || fail "no pair is wrong"
    while read -r form left right _ verdict _; do
        "$tmp/lean" "$form" $core "cases::$left" "cases::$right" > "$tmp/text.lean" < /dev/null
        case $verdict in proved) ask "$left" 0 accepted ;; *) ask "$left" 1 "could not prove the goal" ;; esac
    done < $here/cases/verdicts.txt
    # A right text with one other constant in the right function.
    "$tmp/lean" text $core cases::l_less_a cases::l_less_b > "$tmp/right" < /dev/null
    awk '/^def R/ { r = 1 } r && !done && sub(/\(1 : BitVec 8\)/, "(2 : BitVec 8)") { done = 1 } { print }' "$tmp/right" > "$tmp/text.lean"
    [ "$(diff "$tmp/right" "$tmp/text.lean" | grep -c '^>')" = 1 ] || fail "no constant was changed"
    ask "a changed constant" 1 "could not prove the goal"
    # Lean accepts a theorem from an axiom. We may not.
    printf 'namespace MakotoProof\naxiom cheat : False\ntheorem equivalent : 1 = 2 := cheat.elim\nend MakotoProof\n#print axioms MakotoProof.equivalent\n' > "$tmp/text.lean"
    ask "an axiom" 1 "unapproved Lean axiom: MakotoProof.cheat"
    printf 'theorem other : 1 = 1 := rfl\n#print axioms other\n' > "$tmp/text.lean"
    ask "another theorem" 1 "missing or unexpected Lean theorem dependency report"
    # A directory that is not the pinned installation is no word on a text.
    mkdir "$tmp/bin" "$tmp/include" "$tmp/lib" "$tmp/share"
    status=0
    "$tmp/replay" "$tmp" "$tmp/right" > "$tmp/said" < /dev/null || status=$?
    [ "$status" = 2 ] || { cat "$tmp/said" >&2; fail "another installation: status $status"; }
else echo "equivalence_lean/check.sh: SKIPPED the verdicts of Lean: LEAN names no installation" >&2; fi
echo "equivalence_lean: $(grep -c . $here/cases/texts.txt) answers as recorded from Rust. A text is a question; nothing is proved here."
