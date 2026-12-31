# Fixtures of kotowari/06-bootstrap.md section 4 with an obligation that stays
# open under the Lean profile, and a proof in Lean that its goal is false:
# rows 1, 2, 5, 6 and 7 of the table.
. "$here/lib-lean.sh"
. "$here/lib-soundness.sh"
export ELAN_HOME="$elan" KAMOTSU_JOBS=1

stays_open lie_justifies_unreachable
refute lie_justifies_unreachable 'main::lie#s0.postcondition.1' 'intro h
exact h'

# At the state before the head i = 1: the head reads 1 < 10 and makes i 0, and
# the body leaves 1, so the measure stays 9. The variables are x0_i, x1_i,
# x0_c, x2_i, t0_0 and x3_i.
stays_open loop_head_resets_measure
refute_at loop_head_resets_measure 'main::spin#s1.termination.1' 0 1 true 0 1 1

# 101 is a u8 and not a Pct. What uses the value afterwards is proved.
stays_open refined_component_construction
for kind in array option struct; do refute_at refined_component_construction "main::in_$kind#s0.refinement.1" 101; done

stays_open lemma_equal_measure_in_assert_by
refute_at lemma_equal_measure_in_assert_by 'main::absurd#s1.termination.1' 0

stays_open nat_binder_witnesses
for id in 'main::below_zero#s0.assert.1' 'main::negative_witness#s0.assert.1'; do
    refute nat_binder_witnesses "$id" 'rintro ⟨n, h0, h1⟩
omega'
done
