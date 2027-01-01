# A search of three steps. Each function that it accepts has a proof for all
# inputs, and only these are timed. The report is replayed without the times.
. "$here/lib-search.sh"
transitions source
cp source/src/step.mkt before

note 'Limits that are not allowed, and weaker claims'
search all full-state native 0 95; refuses
search all full-state native 129 95; refuses
search all full-state native 3 100; refuses
search all return-value native 3 95; refuses
search all-success full-state native 3 95; refuses
search all full-state static 3 95; refuses
must test ! -e result

note 'A search'
search all full-state native 3 95
must test "$status" = 0
must cmp source/src/step.mkt before
flat result/synthesis.json > search
states search << 'END'
selection_rule.compiler_profile "release"
selection_rule.tuning.selected 0
attempts[0].family "baseline"
attempts[0].accepted true
END
below search 'attempts[0].native.flags[' > flags
must test -s flags
if grep -q -- '"-mllvm"' flags; then echo "$0: a flag of a tuned profile" >&2; exit 1; fi
n=0
while [ -n "$(value search "attempts[$n].accepted")" ]; do
    if [ "$n" -gt 0 ]; then
        parent=$(value search "attempts[$n].parent")
        must test "$parent" -lt "$n"
        must test "$(value search "attempts[$parent].accepted")" = true
    fi
    if [ "$(value search "attempts[$n].accepted")" = true ]; then
        below search "attempts[$n].native.flags[" | must cmp - flags
        must test "$(below search "attempts[$n].report.equivalence.mutable_parameters[" | wc -l)" -eq 1
        must test "$(below search "attempts[$n].report.equivalence.opaque_helpers[" | wc -l)" -eq 1
        states search << END
attempts[$n].report.proof.assumptions 0
attempts[$n].report.equivalence.method "core-state-semantic-v1"
attempts[$n].report.equivalence.domain "all"
attempts[$n].report.equivalence.mutable_parameters[0] 0
attempts[$n].report.equivalence.opaque_helpers[0] "step::advance"
END
    else
        must test -z "$(below search "attempts[$n].native")"
    fi
    n=$((n+1))
done
must test $n -ge 2
must test $n -le 4
winner=$(value search selected_attempt)
must test "$(value search "attempts[$winner].accepted")" = true
flat result/learn.json > report
below search "attempts[$winner].report" | must cmp - report
note 'two to four functions, each accepted one with its proof, and the report is that of the chosen one'
rm result/synthesis.json
replay result --equivalence full-state
must test "$status" = 0

note 'The placeholder passes the examples and is no equal function'
cp before result/src/step.mkt
replay result --equivalence full-state
must test "$status" != 0

note 'Lean is asked for only by the mode that needs it'
rm -rf result
export ELAN_HOME="$absent"
search all lean-full-state native 3 95
refuses
must test ! -e result
