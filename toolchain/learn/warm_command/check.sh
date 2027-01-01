#!/bin/sh
# Check the modules of the warm starts against recordings.
#   check.sh [COMPILER]        (default target/toolchain/makoto-seed)
# Set PROGRAM and TESTS to programs that build.sh made before.
#
# recorded.tar.gz comes from the command built from revision 48cecfbf.
# loops.txt has what it says about each search of loops.mkt. Where the
# checkout is newer, the text is that of
# crates/kamotsu/src/commands/learn/warm_start/rewrite.rs, and the line has
# the mark `newer`. wide_result and big_result return wide integers, which
# only the checkout accepts. exact/ has functions that the exact learner of that
# revision made, because its warm starts had no wide integers. The other files
# are described in command-check.sh, which runs the complete command.
set -eu
root=$(CDPATH='' cd "$(dirname "$0")/../../.." && pwd -P)
here=$root/toolchain/learn/warm_command
absolute() { case $1 in /*) echo "$1" ;; *) echo "$PWD/$1" ;; esac; }
compiler=$(absolute "${1:-$root/target/toolchain/makoto-seed}")
tmp=$(mktemp -d "${TMPDIR:-/tmp}/lwarm-check.XXXXXXXX")
tmp=$(CDPATH='' cd "$tmp" && pwd -P)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
export TMPDIR="$tmp"
program=$(absolute "${PROGRAM:-$tmp/lwarm_test}")
tests=$(absolute "${TESTS:-$tmp/lwarm_unit}")
if [ ! -x "$program" ] || [ ! -x "$tests" ]; then sh "$here/build.sh" "$compiler" "$program" "$tests"; fi
gzip -dc "$here/recorded.tar.gz" | (cd "$tmp" && tar -xf -)
saved=$tmp/recorded
tab=$(printf '\t')
failed=0
fail() { echo "check.sh: $*" >&2; failed=1; }
get() { "$program" get "$1" "$2"; }
# The checkout also says in each trial how many rows the last fit had
# (numeric.rs). Only an error tree uses others than the whole search.
newer() {
    rows=$(sed -n 's/.*"refit_rows":\([0-9]*\).*/\1/p' "$1")
    sed "s/\(\"rank\":[^,]*,\)\(\"rejection\"\)/\1\"refit_rows\":$rows,\2/g" "$1"
}
# The automatic search of the checkout also tries error trees and boosted trees,
# after the others. Without those that lose it is the recorded one.
tried() {
    sed -E 's/,\{"capacity":[0-9]+,"cost":[^,]*,("depth_limit":[0-9]+,)?"family":"(boosted|error-tree)","rank":null,"refit_rows":[0-9]+,"rejection":"[^"]*","score":(null|\{[^}]*\}),"size":[^,]*,"validation_before_refit":(null|\{[^}]*\})\}//g' "$1"
}

"$tests" || fail "a unit test failed"

# Which loops can start warm.
loops=0
while IFS="$tab" read -r search kind text; do
    code=0
    "$program" loop "$saved/loops.mkt" "$search" > "$tmp/out" 2> "$tmp/err" || code=$?
    if [ "$kind" = accepted ]; then
        if [ "$code" -ne 0 ] || [ -s "$tmp/err" ] || [ ! -s "$tmp/out" ]; then fail "loop $search: exit status $code, $(cat "$tmp/err")"; fi
    elif [ "$code" -ne 1 ] || [ -s "$tmp/out" ] || [ "$(cat "$tmp/err")" != "error[K0603]: $text" ]; then
        fail "loop $search: exit status $code, $(cat "$tmp/err")"
    fi
    loops=$((loops+1))
done < "$saved/loops.txt"

# The text of exact affine predictors. The learner here also tries the
# parameters themselves, so the recorded one is one of its predictors. The
# exact learner leaves an empty line before the function for a quotient
# (exact/mod.rs). A warm start does not (exact/warm/seeds.rs), and that line is
# the only one removed here.
affine=0
while read -r name kinds; do
    if "$program" seeds "$saved/exact/e.mkt" "$name" "${name}_seed" "$kinds" "$saved/exact/$name.rows" affine 0 0.2 > "$tmp/out" 2> "$tmp/err"; then
        # Every predictor follows a line with its errors and one with its model.
        rm -f "$tmp"/one.*
        awk -v out="$tmp/one." '/^exact / { n++; skip = 2 } skip > 0 { skip--; next } { print > (out n) }' "$tmp/out"
        awk '/^$/ && !gone { gone = 1; next } { print }' "$saved/exact/$name.txt" > "$tmp/want"
        found=
        for file in "$tmp"/one.*; do if [ "$(cat "$file")" = "$(cat "$tmp/want")" ]; then found=1; fi; done
        [ -n "$found" ] || fail "affine $name: no predictor has the recorded text"
    else fail "affine $name: $(cat "$tmp/err")"; fi
    affine=$((affine+1))
done < "$saved/exact/names.txt"

# Everything up to the proof of an attempt, and its comparison afterwards.
runs=0
while read -r entry package arguments; do
    # The published package is the same with native selection, and with
    # messages in JSON.
    case $entry in native|json) continue ;; esac
    file=src/x.mkt
    module=x
    if [ "$entry" = general ]; then file=src/calibration.mkt; module=calibration; fi
    # The function is found by the command before the warm start sees it.
    case $entry in contract|itself|taken) continue ;; esac
    cd "$saved/packages/$package"
    core=$saved/cores/$package.json
    set -f
    # The arguments have no blanks.
    # shellcheck disable=SC2086
    set -- --warm-start $arguments
    set +f
    code=0
    "$program" choices "$core" "$file" 0.1 "$@" > "$tmp/out" 2> "$tmp/err" || code=$?
    runs=$((runs+1))
    reason=$(grep '^error' "$saved/$entry.stderr") || reason=
    if [ ! -f "$saved/$entry/learn.json" ]; then
        case $reason in
            *"no verified warm start"*) [ "$code" = 0 ] || fail "$entry: exit status $code, $(cat "$tmp/err")" ;;
            *) if [ "$code" != 1 ] || [ -s "$tmp/out" ] || [ "$(cat "$tmp/err")" != "$reason" ]; then fail "$entry: exit status $code, $(cat "$tmp/err")"; fi ;;
        esac
        continue
    fi
    [ "$code" = 0 ] || { fail "$entry: exit status $code, $(cat "$tmp/err")"; continue; }
    report=$saved/$entry/learn.json
    i=0
    n=$(get "$report" 'attempts.#')
    : > "$tmp/want"
    while [ "$i" -lt "$n" ]; do
        echo "$(get "$report" "attempts.$i.ranks.0") $(get "$report" "attempts.$i.ranks.1") $(get "$report" "attempts.$i.strategy")" >> "$tmp/want"
        i=$((i+1))
    done
    grep -E '^[0-9]+ [0-9]+ [a-z-]+$' "$tmp/out" | sed -n 1,16p > "$tmp/got"
    cmp -s "$tmp/want" "$tmp/got" || fail "$entry: the attempts differ"
    best=$(get "$report" selected_attempt)
    rank=$(get "$report" "attempts.$best.ranks.0")
    way=$(get "$report" "attempts.$best.ranks.1")
    get "$report" model > "$tmp/model"
    newer "$tmp/model" > "$tmp/want"
    awk -v line="$rank $way $(get "$report" "attempts.$best.strategy")" 'on { print; exit } $0 == line { on = 1 }' "$tmp/out" > "$tmp/got"
    if [ "$entry" = automatic ]; then
        tried "$tmp/got" > "$tmp/model"
        mv "$tmp/model" "$tmp/got"
    fi
    cmp -s "$tmp/want" "$tmp/got" || fail "$entry: the member model differs"
    "$program" source "$core" "$file" 0.1 "$rank" "$way" "$@" > "$tmp/out" 2> "$tmp/err" || fail "$entry: $(cat "$tmp/err")"
    cmp -s "$tmp/out" "$saved/$entry/$file" || fail "$entry: the module differs"
    # The calls for the native times are the rows of the comparison.
    "$program" rows "$core" "$file" 0.1 "$@" > "$tmp/got" 2> "$tmp/err" || fail "$entry: $(cat "$tmp/err")"
    i=0
    n=$(get "$report" 'validation.selection_rows.#')
    while [ "$i" -lt "$n" ]; do
        echo "$(get "$report" "validation.selection_rows.$i.input" | tr -d '[]' | tr ',' ' ') $(get "$report" "validation.selection_rows.$i.teacher")"
        i=$((i+1))
    done > "$tmp/want"
    cmp -s "$tmp/want" "$tmp/got" || fail "$entry: the calls for native times differ"
    name=$(get "$report" as)
    item=$(get "$report" item)
    "$program" declare "${file%.mkt}.spec.mkt" "$file" "$module" "${item#*::}" "${name#*::}" > "$tmp/out" 2> "$tmp/err" || fail "$entry: $(cat "$tmp/err")"
    cmp -s "$tmp/out" "$saved/$entry/${file%.mkt}.spec.mkt" || fail "$entry: the specification differs"
    "$program" validate "$core" "$file" 0.1 "$rank" "$way" "$saved/cores/$entry.json" "$@" > "$tmp/out" 2> "$tmp/err" || fail "$entry: $(cat "$tmp/err")"
    get "$report" validation > "$tmp/want"
    cmp -s "$tmp/want" "$tmp/out" || fail "$entry: the member validation differs"
done < "$saved/cases.txt"

# The published affine start on every pair of arguments, not only the rows of
# its training. The loop above compares this module with what the learner
# writes. Here the compiler builds it without contract checks, so a wrong
# answer is counted. Three changed copies show what the count can find: a guess
# of zero only costs time, and a guard that stops one early misses targets with
# the learned guess and with that of zero.
every=$tmp/every
mkdir "$every"
cat > "$every/main.mkt" <<'MAIN'
fn main() uses io {
    let mut met = 0u32;
    for input in 0u32..256 {
        for target in 0u32..256 {
            let found = x::y_learned(input as u8, target as u8) as u32;
            if input <= found + target { met = met + 1; }
        }
    }
    print_uint(met as u64);
    println();
}
MAIN
weaker() { awk '/^pub fn y_learned\(/ { inside = 1 } /^}/ { inside = 0 } inside && /while objective/ { sub(/\(target as i16\)/, "(target as i16) + 1") } { print }' "$1"; }
guess() { awk '/^}/ { skip = 0 } !skip { print } /^fn y_learned_seed\(/ { print "    0u8"; skip = 1 }' "$1"; }
for copy in learned zero early both; do mkdir "$every/$copy"; done
cp "$saved/affine/src/x.mkt" "$every/learned/x.mkt"
guess "$every/learned/x.mkt" > "$every/zero/x.mkt"
weaker "$every/learned/x.mkt" > "$every/early/x.mkt"
weaker "$every/zero/x.mkt" > "$every/both/x.mkt"
for copy in learned zero early both; do
    if [ "$copy" != learned ] && cmp -s "$every/learned/x.mkt" "$every/$copy/x.mkt"; then fail "every pair: the copy $copy is not changed"; fi
    sh "$root/toolchain/build-tool.sh" "$compiler" "$every/main.mkt" "$every/$copy/run" -- "$every/$copy/x" > "$every/$copy/log" 2>&1 &
done
wait
for copy in learned zero early both; do
    met=$("$every/$copy/run") || met=
    case $copy:$met in
        learned:65536|zero:65536) ;;
        early:65536|both:65536) fail "every pair: a guard that stops early was not found in the copy $copy" ;;
        early:[1-9]*|both:[1-9]*) ;;
        *) fail "every pair: the copy $copy met ${met:-no} targets"; cat "$every/$copy/log" >&2 ;;
    esac
done

[ "$failed" = 0 ] || exit 1
echo "$loops loops, $affine affine predictors, $runs runs and all 65,536 pairs of arguments passed"
