#!/bin/sh
# Compare with the unmodified checked compiler and explicit Core counts.
# Deliberately run only finite, known calls without metering.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
evaluate=$(CDPATH='' cd "$here/.." && pwd -P)
root=$(CDPATH='' cd "$evaluate/../../.." && pwd -P)
MAKOTO_TOOLS=${1:-$root/target/toolchain}
export MAKOTO_TOOLS LC_ALL=C
tmp=$(mktemp -d "${TMPDIR:-/tmp}/meter-check.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ -z "${EVALUATE_PARTS:-}" ]; then
    EVALUATE_PARTS=$tmp/parts
    sh "$evaluate/build.sh" "$MAKOTO_TOOLS/makoto-seed" "$EVALUATE_PARTS"
fi
export EVALUATE_PARTS
parts=$EVALUATE_PARTS
trace=MAKOTO_TEST_STEPS

compile() {
    name=$1
    set -- -std=c11 -O1 -fwrapv -fno-strict-aliasing -Werror=return-type -Werror=incompatible-pointer-types
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    if [ "$name" = measured ]; then set -- "$@" "-D$trace"; fi
    "${CC:-cc}" "$@" "$tmp/$name.c" -o "$tmp/$name"
}

read_package() {
    "$MAKOTO_TOOLS/makoto-package" lock "$1" > "$tmp/lock"
    "$MAKOTO_TOOLS/makoto-package" locked "$1" "$tmp/lock" > "$tmp/source"
    "$MAKOTO_TOOLS/makoto-checked" < "$tmp/source" >/dev/null
}

count() {
    echo "Checking $1"
    "$parts/link" "$1" "$parts/runner.mkt" < "$tmp/source" > "$tmp/link"
    sed 1,2d "$tmp/link" > "$tmp/program"
    printf '%b\n' "$2" > "$tmp/input"
    printf '%s\n' "$3" | tr ' ' '\n' | tr '@' ' ' > "$tmp/expected"
    "$MAKOTO_TOOLS/makoto-checked" < "$tmp/program" > "$tmp/ordinary.c"
    "$parts/meter" < "$tmp/program" > "$tmp/measured.c"
    compile ordinary
    compile measured
    if [ "$1" = logic::eager ]; then
        # At zero the ordinary compiler treats the finite guard as true,
        # then trips the second operand's domain check. In Core the left
        # operand is unknown and remains so after evaluating the right.
        # The final disjunction settles the result. The body returns n.
        rc=0
        "$tmp/ordinary" < "$tmp/input" > "$tmp/out" 2> "$tmp/err" || rc=$?
        test "$rc" = 101
        test ! -s "$tmp/out"
        grep -Fxq 'Makoto runtime check failed' "$tmp/err"
        cp "$tmp/input" "$tmp/control"
    else
        "$tmp/ordinary" < "$tmp/input" > "$tmp/control"
    fi
    "$tmp/measured" < "$tmp/input" > "$tmp/output" 2> "$tmp/steps"
    cmp "$tmp/control" "$tmp/output"
    diff -u "$tmp/expected" "$tmp/steps"
}

read_package "$here/cases"
# The side-by-side calls at the exact budget also test per-row reset.
count counts::range '0\n1\n2\n1249999' '8 16 24 10000000'
count counts::fanout '0\n2' '10000000 10000000'
count counts::bounds '0\n1\n3' '9 16 30'
count counts::fall '0\n1\n2' '5 10 15'
count counts::guarded '0\n1\n2\n3\n4' '5 12 19 11 18'
count counts::choose '0\n1' '5 5'
count counts::tail '0\n1\n3' '7 7 4'
# Switch, bind the selected arm and return. The local adds one Let.
count counts::by_flag '0\n1' '3 3'
count counts::via_binding '0\n1' '4 4'
# Call, assertion, implicit unit return and the outer return.
count counts::apply '1\n2' '4 4'
count counts::required '1\n2' '2 2'
# The selected definition occupies one frame. The arguments of the
# outer call in sibling() run before that call consumes a frame.
count counts::descend '0\n1\n1999' '3 8 9998'
count counts::down '0\n1\n1999' '3 8 9998'
count counts::sibling '0\n1\n1998' '9 14 9999'
# Multiplication and addition each cost one at any operand width.
count counts::add '10\n12345678912345678912345678912345678' '3 3'

read_package "$evaluate/cases/basic"
count sample::line 100 4
count sample::parts 80 4
count sample::estimate '1 2 1 0' 9
count sample::measure '6 2 1 0\n6 2 0 0' '13 12'
count sample::extent '1 2 3' 2
count sample::indirect '7\n0' '6 393235'

read_package "$root/examples/learn-general"
count calibration::corrected '100\n0\n32\n192' '20 17 12 16'

refuse() {
    expected=$1
    shift
    rc=0
    sh "$evaluate/evaluate.sh" "$package" --message-format json "$@" \
        > "$tmp/out" 2> "$tmp/err" || rc=$?
    if [ "$rc" != 1 ] || [ -s "$tmp/out" ] || ! grep -Fxq "$expected" "$tmp/err"; then
        echo "Expected failure with no report and '$expected' for $*" >&2
        cat "$tmp/err" "$tmp/out" >&2
        exit 1
    fi
}
package=$here/cases
limit='resource limit: more than 10000000 execution steps. Restrict the inputs with --bounds or --inputs'
echo '[0,2,1]' > "$tmp/branch.json"
refuse "counts::fanout failed at input [1]: $limit" --item counts::fanout --inputs "$tmp/branch.json"
# A complete first set of answers must stay private on a learned failure.
refuse "counts::fanout failed at input [1]: $limit" --item counts::choose --as counts::fanout --inputs "$tmp/branch.json"
echo '[0,1249999,1250000]' > "$tmp/ranges.json"
refuse "counts::range failed at input [1250000]: $limit" --item counts::range --inputs "$tmp/ranges.json"
depth='resource limit: call depth above 2000. Restrict the inputs with --bounds or --inputs'
refuse "counts::descend failed at input [2000]: $depth" --item counts::descend --input 2000
refuse "counts::down failed at input [2000]: $depth" --item counts::down --input 2000
refuse "counts::sibling failed at input [1999]: $depth" --item counts::sibling --input 1999
refuse 'counts::reversed failed at input [2]: a runtime check does not hold' --item counts::reversed --input 2
refuse 'counts::required failed at input [0]: counts::required#s0.assert.1 does not hold' --item counts::required --input 0

# The pinned reader can accept these declarations. Metering must
# still check termination and purity even when the row avoids a call.
package=$tmp/negative
cp -R "$here/cases" "$package"
cat "$here/refusals.mkt" >> "$package/src/counts.mkt"
read_package "$package"
refuse 'evaluate: cannot measure counts::no_measure' --item counts::no_measure --input 0
# The visitor must still inspect both endpoints and the complete
# recursive call, including later expressions. Refuse mutual cycles.
for item in bad_bound bad_inner bad_after first; do
    refuse "evaluate: cannot measure counts::$item" --item "counts::$item" --input 0
done
refuse 'evaluate: cannot measure counts::cycle' --item counts::cycle --input 0
refuse 'evaluate: checked call failed for counts::stalled at input row 0' --item counts::stalled --input 1
# A call that the meter cannot count must not reach it.
for item in floating through_floating; do
    refuse "evaluate: cannot measure counts::$item" --item "counts::$item" --input 0
    grep -Fq 'expected a supported pure library function' "$tmp/err"
done
# Three bindings, the exclusive or and the return. A binding
# includes the operation it stores.
count counts::integral '0\n1' '5 5'
# A legacy helper directory must never run an unmetered program.
mkdir "$tmp/legacy"
( export EVALUATE_PARTS="$tmp/legacy"
  refuse 'evaluate: rebuild the evaluation helpers for metered calls' --item counts::descend --input 1 )
for part in rows report link failure runner.mkt; do cp "$parts/$part" "$tmp/legacy/"; done
cp "$MAKOTO_TOOLS/makoto-checked" "$tmp/legacy/meter"
( export EVALUATE_PARTS="$tmp/legacy"
  refuse 'evaluate: rebuild the evaluation helpers for specification decisions' --item counts::descend --input 1 )

# Each specification check emits steps@peak-depth independently.
# The ordinary runner only receives finite cases with known answers.
trace=MAKOTO_TEST_SPECS
package=$here/specifications
read_package "$package"
count limits::scalar '1\n2' '4@0 3@0 7@0 4@0 3@0 7@0'
count limits::chained '0\n99' '15@0 15@0'
count limits::vector '3 4 5' '35@0'
count limits::saved '3 4 5' '35@0'
count limits::cast '0' '5@0 5@0 15@0'
count limits::check_loop '0\n2' '5@0 2@0 5@0 2@0 5@0 2@0 5@0 2@0'
count limits::assertion '1\n2' '4@0 8@0 4@0 12@0'
# One Quantifier, lower bound, Lift and upper bound. Each iteration
# costs one enumeration step and three nodes for i == i.
count limits::exact '0\n1\n499999' '4@0 4@0 3@0 8@0 4@0 3@0 2000000@0 4@0 3@0'
count limits::wrapped '1\n499999' '8@0 2000000@0'
count limits::two '499999' '2000000@0 2000000@0 2000000@0'
count limits::one_more '0\n499998' '4@0 5@0 4@0 1999997@0'
# Dependent inner bounds cost two nodes for each outer binding.
count limits::pair '0\n1\n2\n3' '4@0 7@0 14@0 25@0'
# A separate nested quantifier adds one more node per outer binding.
count limits::nested '0\n1\n2\n3' '4@0 8@0 16@0 28@0'
count limits::early '1\n500000' '8@0 8@0'
count limits::outer '1\n8' '12@0 12@0'
count limits::short '0\n500000' '9@0 5@0'
# ready(n) takes 8+8*n steps and n+1 logical calls. The second
# wrapper adds a call and an operand, sharing the same evaluator.
count limits::ladder '0\n1\n999' '8@1 16@2 8000@1000'
count limits::through '0\n998' '10@2 7994@1000'
count limits::local '0\n999' '8@1 8000@1000'
count limits::repeat '0\n1' '8@1 2@0 16@2 2@0 8@1 2@0'
count limits::inner 1 '9@1'
count limits::failed 1 '6@0'
count limits::bad 1 '8@0'

# Test each refusal through the public command. The second clause
# of one_more visits the same 499,999 elements with one extra Not.
echo '[0,499998,499999]' > "$tmp/near.json"
extra='limits::one_more failed at input [499999]: cannot decide limits::one_more#entry.precondition.2'
refuse "$extra" --item limits::one_more --inputs "$tmp/near.json"
refuse "$extra" --item limits::exact --as limits::one_more --inputs "$tmp/near.json"
refuse 'limits::exact failed at input [500000]: cannot decide limits::exact#entry.precondition.1' --item limits::exact --input 500000
refuse 'limits::ladder failed at input [1000]: cannot decide limits::ladder#entry.precondition.1' --item limits::ladder --input 1000
refuse 'limits::through failed at input [999]: cannot decide limits::through#entry.precondition.1' --item limits::through --input 999
refuse 'limits::unbounded failed at input [1]: cannot decide limits::unbounded#entry.precondition.1' --item limits::unbounded --input 1
refuse 'input row 0 violates the precondition of limits::early' --item limits::early --input 0
for item in failed inner; do
    refuse "limits::$item failed at input [0]: a runtime check does not hold" --item "limits::$item" --input 0
done
for item in bad assertion; do
    refuse "limits::$item failed at input [500000]: cannot decide a runtime check within the specification limits" --item "limits::$item" --input 500000
done
for item in local repeat; do
    refuse "limits::$item failed at input [1000]: cannot decide a runtime check within the specification limits" --item "limits::$item" --input 1000
done

package=$here/decisions
read_package "$package"
# One unknown call is four nodes including the argument lift. An
# ordered comparison costs four, equality three, a connective one.
count logic::either '1\n20' '9@1 9@1'
count logic::both '1\n20' '9@1 9@1'
count logic::implies '1\n20' '9@1 9@1'
count logic::nested '0\n1' '15@1 15@1'
count logic::divided '0\n1' '15@1 12@1'
count logic::eager 0 '15@1'
count logic::plain 1 '10@1'
# The first binding is undecided. The next one determines the answer.
count logic::later '2\n100' '17@1 17@1'
count logic::counter '2\n100' '18@1 18@1'
count logic::bounded '2\n100' '21@1 21@1'
# A depth refusal spends 8,002 steps. Keep that cost and release all
# 1,000 active frames before re-entering the same recursive model.
count logic::again '0\n999' '8011@1000 8@1 16003@1000 8000@1000'
count logic::exhausted 499998 '1999997@0'

unknown() {
    refuse "logic::$1 failed at input [$2]: cannot decide logic::$1#entry.precondition.$3" \
        --item "logic::$1" --input "$2"
}
for item in either both implies unresolved_only; do unknown "$item" 0 1; done
for item in later counter bounded eager; do unknown "$item" 1 1; done
unknown again 1000 1
# No steps remain to evaluate the potentially decisive right operand.
unknown exhausted 499999 1
# A later binding is not guarded by the unknown preceding binding.
refuse 'logic::invalid failed at input [2]: a runtime check does not hold' --item logic::invalid --input 2
refuse 'logic::plain failed at input [0]: a runtime check does not hold' --item logic::plain --input 0
# A false entry clause outranks an unknown and a domain error. Otherwise
# the first unknown entry wins. A definite body violation beats a domain.
refuse 'input row 0 violates the precondition of logic::order' --item logic::order --input 0
unknown order 2 2
unknown before 0 2
refuse 'logic::body failed at input [0]: logic::body#s0.assert.1 does not hold' --item logic::body --input 0
refuse 'logic::after failed at input [0]: logic::after#s0.postcondition.2 does not hold' --item logic::after --input 0
echo '[2,1]' > "$tmp/decision.json"
refuse 'logic::later failed at input [1]: cannot decide logic::later#entry.precondition.1' \
    --item logic::either --as logic::later --inputs "$tmp/decision.json"
echo 'Checked execution and specification limits, runner agreement and no partial reports.'

sh "$here/contract-check.sh" "$MAKOTO_TOOLS"
