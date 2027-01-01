# The proofs that two functions agree go through twelve nested loops, one
# trip each, whose innermost one calls a function: by induction, with every
# reply of the call, and by complete execution with an exact count of steps.
. "$here/lib.sh"
depth=12
pair() { # DIRECTORY MORE
    language=0.2.0 profile=makoto-linear/4
    package "$1" depth step
    language='' profile=
    DEPTH=$depth MORE=$2 awk 'BEGIN {
        depth = ENVIRON["DEPTH"]
        print "fn visit(state: &mut u8) { state = 0; }"
        for (which = 1; which <= 2; which++) {
            print "pub fn " (which == 1 ? "original" : "candidate") "(state: &mut u8) -> u8 {"
            for (i = 0; i < depth; i++) {
                print "let mut level" i " = 0u8;"
                print "while level" i " < 1 invariant level" i " <= 1 decreases 1 - level" i " {"
            }
            print "visit(&mut state); " (which == 1 ? "" : ENVIRON["MORE"])
            for (i = depth - 1; i >= 0; i--) print "level" i " += 1;\n}"
            print "0\n}"
        }
    }' > "$1/src/step.mkt"
    for name in original candidate; do
        echo "pub fn $name(state: &mut u8) -> u8 ensures result == 0;
example $name(0 => 0) == 0;
example $name(0 => 0) != 1;"
    done > "$1/src/step.spec.mkt"
}
compared() { # DIRECTORY OPTION ...
    compared_from=$1
    shift
    rm -rf out
    json --package "$compared_from" learn --compare --item step::original --as step::candidate "$@" --out "$work/out"
    # The report of the comparison is long. What matters of it is below.
    { grep -v '^{"as":' "$log/$step.out" || :; } > "$log/said"
    mv "$log/said" "$log/$step.out"
    brief
    [ -d out ] || return 0
    for file in out/*.json; do flat "$file"; done | grep -E '(max_loop_depth|inductive_loops|fully_executed_loops|matched_calls|candidate_maximum\.steps|lean_loops|status) ' | record 'what the proof says'
}
note 'A write that changes nothing'
pair same 'state = state +% 0;'
compared same --equivalence full-state --prove-equivalent all
note 'A write that is only right for what the call does here'
pair other 'state = 0;'
compared other --equivalence full-state --prove-equivalent all
note 'The number of steps'
pair steps ''
compared steps --prove-refinement timed --deadline 1000
steps=$(for file in out/*.json; do flat "$file"; done | sed -n 's/.*candidate_maximum\.steps //p' | head -1)
must test -n "$steps"
must test "$steps" -ge $((2 * depth))
for deadline in "$steps" $((steps - 1)); do compared steps --prove-refinement timed --deadline "$deadline"; done
