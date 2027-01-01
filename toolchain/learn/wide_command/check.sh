#!/bin/sh
# Check the models of wide records against recordings.
#   check.sh [COMPILER [TOOLS]]     (default target/toolchain/makoto-seed)
# Set PROGRAM to a program that build.sh made before. TOOLS is the directory
# with `makotoc` and `kamotsu` of a Makoto installation. With it the learned
# bodies are also compiled and tested in their packages. Without it that part
# is not run, and the last line says so.
#
# recorded.tar.gz comes from the command built from revision 48cecfbf, run on
# the packages in packages/. cores/ has their canonical Core.
#   runs.txt      the runs. reports/ has the members `model` and `validation`
#                 and the published body of each, candidates/ the Core of the
#                 published packages
#   refusals.txt  the words of each refusal of an input or an option
#   failed.txt    the words of each fit or validation that fails
#   others.txt    requests that the command gave to another learner
#   newer.txt     the members of the checkout that this revision does not
#                 write. Nothing else may differ
# asserted/ has the values that crates/kamotsu/tests/learn/bit_tree.rs and
# crates/kamotsu/src/commands/learn/bit_tree/cases.rs require. The bounds that
# they require are written below.
set -eu
root=$(CDPATH='' cd "$(dirname "$0")/../../.." && pwd -P)
here=$root/toolchain/learn/wide_command
absolute() { case $1 in /*) echo "$1" ;; *) echo "$PWD/$1" ;; esac; }
compiler=$(absolute "${1:-$root/target/toolchain/makoto-seed}")
tools=${2:+$(absolute "$2")}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/lwide-check.XXXXXXXX")
tmp=$(CDPATH='' cd "$tmp" && pwd -P)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
export TMPDIR="$tmp" LC_ALL=C
program=$(absolute "${PROGRAM:-$tmp/learn-wide}")
[ -x "$program" ] || sh "$here/build.sh" "$compiler" "$program"
gzip -dc "$here/recorded.tar.gz" | (cd "$tmp" && tar -xf -)
saved=$tmp/recorded
tab=$(printf '\t')
failed=0
fail() { echo "check.sh: $*" >&2; failed=1; }
# A summary is only printed while nothing has failed.
passed() { if [ "$failed" = 0 ]; then echo "$*"; fi; }

# A run of the program: status in $code, its outputs in out and err.
# shellcheck disable=SC2086
run() { code=0; "$program" "$@" > "$tmp/out" 2> "$tmp/err" || code=$?; }
refused() { # NAME TEXT
    [ "$code" = 1 ] && [ ! -s "$tmp/out" ] && [ "$(cat "$tmp/err")" = "$2" ] || fail "$1: status $code, $(cat "$tmp/err"), not the refusal $2"
}
# The report is the last line of `fit`, and the body is everything before it.
split() { sed '$d' "$tmp/out" > "$tmp/body"; tail -n 1 "$tmp/out" > "$tmp/model"; }
# Members that only one report has, or that are not equal, but for those
# whose names the expression $4 has.
same() { # NAME REPORT RECORDED [NAMES]
    "$program" differ "$2" "$3" > "$tmp/differ" || { fail "$1: cannot compare the reports"; return; }
    if [ "${4:-}" ]; then
        # Status 1 says that no line is left. Any other is a faulty expression.
        grep -v -E "$4" "$tmp/differ" > "$tmp/rest" || [ "$?" = 1 ] || { fail "$1: cannot select the members"; return; }
    else cp "$tmp/differ" "$tmp/rest"; fi
    [ ! -s "$tmp/rest" ] || fail "$1: $(head -n 5 "$tmp/rest")"
}
newer=$(paste -s -d '|' "$saved/newer.txt")
# An empty expression has every line, and would accept each difference.
if [ -z "$newer" ] || echo x | grep -q -E "$newer"; then echo "check.sh: newer.txt is not a list of members" >&2; exit 1; fi

# Columns and refusals of the layout.
count=0
while IFS="$tab" read -r name core arguments text; do
    # The arguments have no blanks inside.
    # shellcheck disable=SC2086
    run fit "$saved/cores/$core.core" $arguments
    refused "$name" "$text"
    count=$((count+1))
done < "$saved/refusals.txt"
passed "$count refusals have the recorded words"

# A fit that fails or runs out of its budget is a refusal with the recorded
# words. It never counts as a request for another learner. A model that is
# right on its training rows only is refused later, when it is validated.
: > "$tmp/later"
count=0
while IFS="$tab" read -r name core arguments text; do
    # shellcheck disable=SC2086
    run fit "$saved/cores/$core.core" $arguments
    if [ "$code" = 0 ]; then
        split
        cp "$tmp/body" "$tmp/$name.body"
        printf '%s\t%s\t%s\t%s\n' "$name" "$core" "$arguments" "$text" >> "$tmp/later"
        continue
    fi
    # The checkout adds the work of a failed induction, which the recorded
    # revision does not say.
    case $arguments in *--induce*)
        sed -E 's/ \(work=[0-9]+, candidates=[0-9]+, peak_classes=[0-9]+, rounds=[0-9]+, fallbacks=[0-9]+, queries=[0-9]+\)$//' "$tmp/err" > "$tmp/words"
        ! cmp -s "$tmp/err" "$tmp/words" || fail "$name: the work is missing"
        mv "$tmp/words" "$tmp/err" ;;
    esac
    refused "$name" "$text"
    count=$((count+1))
done < "$saved/failed.txt"
passed "$count fits fail with the recorded words, and $(wc -l < "$tmp/later" | tr -d ' ') wait for their validation"

# Requests without a method that do not belong here.
count=0
while IFS="$tab" read -r name core arguments; do
    # shellcheck disable=SC2086
    run fit "$saved/cores/$core.core" $arguments
    refused "$name" "not a wide record"
    count=$((count+1))
done < "$saved/others.txt"
passed "$count requests are left to the other learners"

# Every row, answer, step, model and body.
count=0
while IFS="$tab" read -r name core arguments; do
    # shellcheck disable=SC2086
    run fit "$saved/cores/$core.core" $arguments
    if [ "$code" != 0 ]; then fail "$name: status $code, $(cat "$tmp/err")"; continue; fi
    split
    cmp -s "$tmp/body" "$saved/reports/$name.body" || fail "$name: another body"
    same "$name" "$tmp/model" "$saved/reports/$name.model" "$newer"
    # shellcheck disable=SC2086
    run validate "$saved/cores/$core.core" "$saved/candidates/$name.core" $arguments
    if [ "$code" != 0 ]; then fail "$name: validation has status $code, $(cat "$tmp/err")"; continue; fi
    same "$name" "$tmp/out" "$saved/reports/$name.validation"
    count=$((count+1))
done < "$saved/runs.txt"
passed "$count models have the recorded body, report and validation"

# What the tests of the checkout require. Members that they do not name are
# free, and the bounds stand here.
n() { "$program" value "$tmp/model" "$1"; }
bound() { # NAME TEXT TEST ...
    name=$1 text=$2; shift 2
    [ "$@" ] || fail "$name: not $text"
}
bounds() {
    calls=$(n additional_queries)
    case $1 in
    pair8|pair64) bound "$1" "work = size_work + learned_work" "$(n search.work)" -eq $(($(n search.size_work)+$(n search.learned_work))) ;;
    induced|ranked) return ;;
    *) bound "$1" "calls <= query limit" "$calls" -le "$(n counterexamples.query_limit | grep . || echo 65536)" ;;
    esac
    case $1 in
    pair64)
        side=$(n counterexamples.grid_side)
        bound "$1" "side > 138" "$side" -gt 138
        bound "$1" "calls <= 65536" "$calls" -le 65536
        bound "$1" "checked = 128 + calls" "$(n counterexamples.checked)" -eq $((128+calls))
        bound "$1" "the whole grid is checked" $((128+calls)) -ge $((side*side)) ;;
    guided) bound "$1" "guided_queries >= 9" "$(n counterexamples.guided_queries)" -ge 9 ;;
    opaque) found=$(n counterexamples.value_queries); bound "$1" "0 < value_queries <= calls" "$found" -gt 0 -a "$found" -le "$calls" ;;
    interval)
        found=$(n counterexamples.opaque_queries)
        bound "$1" "0 < opaque_queries <= calls" "$found" -gt 0 -a "$found" -le "$calls"
        bound "$1" "opaque_found > 0" "$(n counterexamples.opaque_found)" -gt 0 ;;
    feedback|three-*)
        found=$(n counterexamples.feedback_queries)
        bound "$1" "feedback_found <= feedback_queries <= calls" "$found" -ge "$(n counterexamples.feedback_found)" -a "$found" -le "$calls" ;;
    esac
    case $1 in three-bit)
        bits=$(n counterexamples.feedback_bits)
        # The test asks for at least as many bits. docs/learn.md says equal.
        bound "$1" "feedback_queries = feedback_bits <= calls" "$found" -eq "$bits" -a "$bits" -le "$calls" ;;
    esac
    # Members of another mode.
    absent='trials trees graph representation'
    case $1 in
    guided) absent='counterexamples.grid_side' ;;
    feedback|three-feedback) absent='probe_values probe_values_digest value_queries guidance_values guided_queries feedback_bits' ;;
    three-bit) absent='probe_values probe_values_digest value_queries guidance_values guided_queries' ;;
    opaque) absent='guidance_values guided_queries guided_found feedback_queries feedback_found' ;;
    interval) absent='guided_queries guidance_values' ;;
    esac
    for member in $absent; do
        case $1 in induced|ranked|guided|pair*) ;; *) member=counterexamples.$member ;; esac
        [ -z "$(n "$member")" ] || fail "$1: the report has $member"
    done
}
count=0
while IFS="$tab" read -r name core arguments; do
    arguments=$(echo "$arguments" | sed "s|VALUES|$saved/values.json|")
    # shellcheck disable=SC2086
    run fit "$saved/cores/$core.core" $arguments
    if [ "$code" != 0 ]; then fail "$name: status $code, $(cat "$tmp/err")"; continue; fi
    split
    same "$name" "$tmp/model" "$saved/asserted/$name.json" '^only here '
    bounds "$name"
    cp "$tmp/body" "$tmp/$name.body"
    cp "$tmp/model" "$tmp/$name.model"
    count=$((count+1))
done < "$saved/asserted.txt"
# The ranking changes the order of the search and its cost table, nothing else.
"$program" differ "$tmp/ranked.model" "$tmp/induced.model" > "$tmp/differ" || fail "ranked: no comparison"
[ "$(grep -c -v -E '^(here|recorded) /(ranking|cost_table_digest) ' "$tmp/differ" || :)" = 0 ] || fail "ranked: $(cat "$tmp/differ")"
digest=$("$program" value "$tmp/ranked.model" cost_table_digest)
case $digest in '"sha256:'*) ;; *) fail "ranked: the digest is $digest" ;; esac
[ "${#digest}" = 73 ] || fail "ranked: the digest is $digest"
passed "$count models have the members that the tests require"

# Refusals that the tests require by a part of their words.
count=0
while IFS="$tab" read -r name core arguments words; do
    arguments=$(echo "$arguments" | sed "s|TWO|$saved/two.json|; s|TWICE|$saved/twice.json|")
    # shellcheck disable=SC2086
    run fit "$saved/cores/$core.core" $arguments
    [ "$code" = 1 ] && [ ! -s "$tmp/out" ] || fail "$name: status $code"
    first=${words%%;*}
    grep -q -F -e "$first" "$tmp/err" && grep -q -F -e "${words#*;}" "$tmp/err" || fail "$name: not $words, $(cat "$tmp/err")"
    count=$((count+1))
done < "$saved/words.txt"
passed "$count refusals have the words that the tests require"

# cases.rs: names that are not given, too few and too many samples, columns that have changed,
# absent options, and a preview that is not the model.
run stale "$saved/cores/cmd.core" "$saved/cores/cmd18.core"
[ "$code" = 0 ] && grep -q "parameter names" "$tmp/out" && [ "$(grep -c budget "$tmp/out")" = 2 ] && grep -q "layout changed" "$tmp/out" || fail "stale: status $code, $(cat "$tmp/out" "$tmp/err")"
run padding "$saved/cores/cmdopt.core" main::exact main::preview 128
absent=$(sed -n 's/^rows 128 absent \([0-9]*\) not zero 0$/\1/p' "$tmp/out")
[ "$code" = 0 ] && [ "${absent:-0}" -ge 1 ] && [ "$absent" -lt 128 ] || fail "padding: status $code, $(cat "$tmp/out" "$tmp/err")"
run validate "$saved/cores/cmdopt.core" "$saved/cores/cmdopt.core" --item main::exact --as main::preview --samples 128 --max-error 0 --architecture bit-tree
[ "$code" = 1 ] && grep -q "training row" "$tmp/err" || fail "another body: status $code, $(cat "$tmp/err")"
passed "changed names, other numbers of samples, changed columns, absent options and another body are refused"

[ "$failed" = 0 ] || exit 1
if [ -z "$tools" ]; then echo "no TOOLS: the learned packages were not compiled or tested, and the waiting models not validated"; exit 0; fi

# The published packages: a new body, the checked Core of the whole package,
# the three panels again, and the examples, which are added after fitting.
export HOME="$tmp/home" XDG_CACHE_HOME="$tmp/cache"
mkdir "$tmp/home" "$tmp/cache" "$tmp/work"
put_body() { # SOURCE BODY: the source with another body of `preview`
    awk -v file="$2" '
        BEGIN { while ((getline line < file) > 0) text = text (n++ ? "\n" : "") line }
        { all = all $0 "\n" }
        END {
            at = index(all,"fn preview"); rest = substr(all,at); start = index(rest,"{"); depth = 0
            for (i = start; i <= length(rest); i++) {
                c = substr(rest,i,1)
                if (c == "{") depth++
                if (c == "}" && --depth == 0) break
            }
            printf "%s%s%s", substr(all,1,at+start-2), text, substr(rest,i+1)
        }' "$1"
}
checked() { # NAME CORE FILE BODY ARGUMENTS: validate the package with a new body
    package=$tmp/work/$1
    cp -R "$saved/packages/$2" "$package"
    put_body "$saved/packages/$2/src/$3.mkt" "$4" > "$package/src/$3.mkt"
    if ! "$tools/makotoc" emit-core "$package" > "$tmp/new.core" 2> "$tmp/err"; then fail "$1: $(cat "$tmp/err")"; return 1; fi
    # shellcheck disable=SC2086
    run validate "$saved/cores/$2.core" "$tmp/new.core" $5
}
published() { # NAME CORE FILE BODY ARGUMENTS: validate it, and it must be exact
    checked "$@" || return 1
    if [ "$code" != 0 ]; then fail "$1: validation has status $code, $(cat "$tmp/err")"; return 1; fi
    for panel in training random_holdout boundary_holdout; do
        inputs=$("$program" value "$tmp/out" $panel.inputs)
        [ "$inputs" = "$("$program" value "$tmp/out" $panel.exact)" ] || fail "$1: $panel is not exact"
        "$program" value "$tmp/out" $panel.rows_digest
    done > "$tmp/digests"
    [ "$("$program" value "$tmp/out" exact)" = "$("$program" value "$tmp/out" inputs)" ] || fail "$1: not exact"
}
count=0
while IFS="$tab" read -r name core arguments; do
    [ -s "$tmp/$name.body" ] || continue
    arguments=$(echo "$arguments" | sed "s|VALUES|$saved/values.json|")
    published "$name" "$core" tone "$tmp/$name.body" "$arguments" || continue
    sed -n "s/^$name$tab//p" "$saved/examples.txt" >> "$tmp/work/$name/src/tone.spec.mkt"
    "$tools/kamotsu" --package "$tmp/work/$name" test > "$tmp/out" 2>&1 || fail "$name: $(tail -n 20 "$tmp/out")"
    count=$((count+1))
done < "$saved/asserted.txt"
# K/bit_tree/cases.rs: each method finds the last channel, and every method is
# compared on the same rows.
: > "$tmp/first"
for entry in "bit-tree --architecture bit-tree" "graph --discover" "numeric-expansion --learn-representation" "program --induce" "memory --learn-memory" "affine "; do
    family=${entry%% *}
    arguments="--item main::exact --as main::preview --samples 128 --max-error 0 ${entry#* }"
    # shellcheck disable=SC2086
    run fit "$saved/cores/cmd.core" $arguments
    if [ "$code" != 0 ]; then fail "$family: status $code, $(cat "$tmp/err")"; continue; fi
    split
    more=$(n additional_queries)
    [ "$(n family)" = "\"$family\"" ] && [ "$(n scalar_coordinates)" = 20 ] && [ "$(n active_columns)" = '[19]' ] \
        && [ "$(n active_features)" = '["r.channels[16]"]' ] && [ "$(n observations)" = $((128+${more:-0})) ] || fail "$family: $(cat "$tmp/model")"
    if [ "$family" = affine ]; then
        [ "$(n "trials.$(n selected_trial).family")" = '"affine"' ] && [ $(($(n training_rows)+$(n validation_rows))) = 128 ] || fail "$family: $(cat "$tmp/model")"
    else [ -z "$(n trials)" ] || fail "$family: trials"; fi
    published "$family" cmd main "$tmp/body" "$arguments" || continue
    [ "$(sort -u "$tmp/digests" | wc -l | tr -d ' ')" = 3 ] || fail "$family: two panels have the same rows"
    [ -s "$tmp/first" ] || cp "$tmp/digests" "$tmp/first"
    cmp -s "$tmp/digests" "$tmp/first" || fail "$family: other rows than the methods before"
    [ "$("$program" value "$tmp/out" training.exact) $("$program" value "$tmp/out" random_holdout.exact) $("$program" value "$tmp/out" boundary_holdout.exact)" = "128 4096 512" ] || fail "$family: $(cat "$tmp/out")"
    count=$((count+1))
done
arguments="--item main::exact --as main::preview --samples 128 --max-error 0 --architecture bit-tree"
# shellcheck disable=SC2086
run fit "$saved/cores/cmdopt.core" $arguments
split
[ "$(n active_features)" = '["r.history.value.level"]' ] || fail "options: $(cat "$tmp/model")"
if published options cmdopt main "$tmp/body" "$arguments"; then
    [ "$("$program" value "$tmp/out" exact)" = 4736 ] || fail "options: $(cat "$tmp/out")"
    count=$((count+1))
fi
passed "$count published packages are exact on every panel, and their examples pass"

# Models that are wrong outside their training rows.
count=0
while IFS="$tab" read -r name core arguments text; do
    checked "$name" "$core" tone "$tmp/$name.body" "$arguments" || continue
    refused "$name" "$text"
    count=$((count+1))
done < "$tmp/later"
passed "$count models are refused by their validation with the recorded words"
[ "$failed" = 0 ] || exit 1
