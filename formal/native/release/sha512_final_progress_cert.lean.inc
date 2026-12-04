-- Each submitted row starts with concrete control registers. Checking
-- adjacent rows avoids repeatedly normalizing an unevaluated chain of states.
structure Mark where
  state : State
  result : Result

def edgeOK (p : Array Op) (c : Case) (m : Mark) (n : Option Mark) : Bool := Id.run do
  let some o := p[m.state.pc]? | return false
  match step o c m.state, n with
  | .done e, none => return m.result == ⟨1,0,e⟩
  | .next t, some k =>
    return t == k.state && m.result == {k.result with cost := k.result.cost+1}
  | .compressor t, some k =>
    return t == k.state && m.result == {k.result with cost := k.result.cost+4802, calls := k.result.calls+1}
  | _,_ => return false

def chain (p : Array Op) (c : Case) : Mark → List Mark → Bool
  | m, [] => edgeOK p c m none
  | m, n::rest => edgeOK p c m (some n) && chain p c n rest

theorem chainSound {p c m rest} (ok : chain p c m rest = true) : Runs p c m.state m.result := by
  induction rest generalizing m with
  | nil =>
    change edgeOK p c m none = true at ok
    cases fetch : p[m.state.pc]? with
    | none => simp [edgeOK,fetch] at ok
    | some o =>
      cases advance : step o c m.state <;> simp [edgeOK,fetch,advance] at ok
      rename_i exit
      rw [ok]
      exact .terminal fetch advance
  | cons n tail ih =>
    obtain ⟨ed,more⟩ := Bool.and_eq_true_iff.mp ok
    have cont := ih more
    cases fetch : p[m.state.pc]? with
    | none => simp [edgeOK,fetch] at ed
    | some o =>
      cases advance : step o c m.state with
      | done end_ => simp [edgeOK,fetch,advance] at ed
      | next t =>
        simp [edgeOK,fetch,advance] at ed
        rw [ed.1] at advance
        rw [ed.2]
        exact .next fetch advance cont
      | compressor t =>
        simp [edgeOK,fetch,advance] at ed
        rw [ed.1] at advance
        rw [ed.2]
        exact .compress fetch advance CompressorSha512.allInputs cont
