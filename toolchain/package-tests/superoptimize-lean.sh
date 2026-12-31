# The search with Lean as the judge, other inputs for a tie, and the choice
# between two sets of flags. Lean checks the chosen function again without the
# times.
. "$here/lib-search.sh"
with_lean
command -v clang > /dev/null || skip 'because this host has no clang'
transitions source
printf '[[19,0,0],[1,1,0]]' > source/validation.json
search all lean-full-state native 3 95 --target native --tie-inputs validation.json --compiler-profile auto
must test "$status" = 0
flat result/synthesis.json > search
flat result/learn.json > report
below search "attempts[$(value search selected_attempt)].report" | must cmp - report
states search << 'END'
selection_rule.tie_rows 2
selection_rule.compiler_profile "auto"
END
must test "$(below search 'selection_rule.tuning.profiles[' | sed 's/\].*//' | sort -u | wc -l)" -eq 2
states report << 'END'
proof.assumptions 0
equivalence.lean.protocol "lean4-leanchecker-v1"
END
note 'the report is that of the chosen function'
rm result/synthesis.json
replay result --equivalence lean-full-state
must test "$status" = 0
