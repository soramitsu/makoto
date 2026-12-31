# Rows 8, 11, 12, 22 and 23 of the table in kotowari/06-bootstrap.md section
# 4, as in soundness-open.sh.
. "$here/lib-lean.sh"
. "$here/lib-soundness.sh"
export ELAN_HOME="$elan" KAMOTSU_JOBS=1

# The final length 1 is not that of the entry, and 50 is not a Small. The
# negated postconditions are true.
stays_open negative_example_shape
refute negative_example_shape 'main::@example2#d.example.1' 'intro h
have h3 := h.2.2
revert h3
decide'
for goal in example refinement; do
    refute negative_example_shape "main::@example4#d.$goal.1" 'intro h
omega'
done

stays_open int_literal_subtraction
refute int_literal_subtraction 'main::zero#s0.assert.1' omega

# The conclusion of the lemma is proved from the result that stays open.
stays_open seq_nat_push_negative
refute_at seq_nat_push_negative 'main::bad#d.refinement.1' '([] : List Int)'
refute seq_nat_push_negative 'main::bad#d.refinement.2' 'intro h
have h2 := h ([] : List Int) (by fact) 0 (by omega) (by decide)
revert h2
decide'

stays_open requires_own_definedness
refute_at requires_own_definedness 'main::f#d.spec_wf.1' 0

stays_open strict_comparison_chain
refute_at strict_comparison_chain 'main::f#d.spec_wf.1' 0
