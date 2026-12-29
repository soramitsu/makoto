def agrees (lo hi pc w depth expected : Nat) (internal : Bool) : Bool :=
  let target := m_call.sf_target pc (w % 2^26) 26
  let event := if internal then Event.localStep ⟨expected, depth⟩ else Event.tailCall expected depth
  w >>> 26 == 5 && target == (expected : Int) &&
    m_call.sf_word m_call.sf_rank m_call.sf_import m_call.sf_protected m_call.sf_probe lo hi pc w &&
    !m_call.sf_protected expected && (internal == (lo ≤ expected && expected < hi)) &&
    (internal || (depth == 0 && 0 < m_call.sf_rank expected && m_call.sf_rank expected < m_call.sf_rank lo)) &&
    decide (eval ⟨#[], #[], #[], #[]⟩ lo hi w ⟨pc, depth⟩ = some [event])
