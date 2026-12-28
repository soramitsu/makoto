theorem replayEdge @0@
    (g0 : @1@)
    (b0_n : MakotoPkg.m_kvstore.T_07b6669656c647323556e646f4e6f64657d) (branch : x0_u = some b0_n) :
    0 ≤ m_kvstore.sf_depth_of x0_u ∧ m_kvstore.sf_depth_of b0_n.f_rest < m_kvstore.sf_depth_of x0_u := by
  have node := g0.2 b0_n branch
  have inv := node.2
  have bound := node.1.2.2.2.1
  rw [branch]
  unfold m_kvstore.sf_depth_of
  cases link : b0_n.f_rest <;> simp [link] at inv ⊢ <;> omega
