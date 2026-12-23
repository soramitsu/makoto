import WovenReplay

/-! Recover the two loop bodies, the intervening arithmetic and live
branch directly from the same caller that supplied the call plans. -/
namespace Makoto.S1.Woven
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

def Parsed (p : Schema.Program) (q : Shape) (body : List Schema.Stmt) :=
  ∃ fill init loop ret outer, p.fns[6]? = some fill ∧ fill.body = some [init,loop,ret] ∧
    Grid.readLoop q.n (q.n+4) 0 [init,loop] = some (q.u,outer) ∧
    Grid.readLoop (q.n+2) (q.n+7) 5 outer = some (q.v,body) ∧
    arithmetic q.n (body.take 6) = true ∧
    readPair q.n (q.n+14) 16 q.first ((body.drop 6).take 2) = some q.ends ∧
    fork {q with threshold := 0} (body.drop 8) = some q.threshold

theorem parsed {p : Schema.Program} {q : Shape} (h : interpret p = some q) :
    ∃ body, Parsed p q body := by
  obtain ⟨fill,at6,read⟩ := Option.bind_eq_some_iff.mp (decoded_caller h)
  unfold caller at read
  simp only [Bind.bind,Option.bind_eq_some_iff] at read
  obtain ⟨_,_,sizes,_,_,bound,t⟩ := read
  split at t
  · simp only [Option.bind_eq_some_iff] at t
    obtain ⟨u,_,v,_,limits,_,_,code,r⟩ := t
    split at r
    · simp only [Option.bind_eq_some_iff] at r
      obtain ⟨⟨x,outer⟩,first,⟨y,body⟩,second,_,steps,ends,pair,threshold,branch,res⟩ := r
      cases res
      unfold guard at steps bound
      split at steps <;> try contradiction
      split at bound <;> try contradiction
      rename_i a b
      simp only [Bool.and_eq_true,beq_iff_eq] at a b
      obtain ⟨⟨⟨rfl,rfl⟩,_⟩,arith⟩ := a
      refine ⟨body,fill,_,_,_,outer,at6,code,?_,?_,?_,?_,branch⟩
      · simp only [Shape.n,b.1,first]
      · simp only [Shape.n,b.1]; exact second
      · simp only [Shape.n,b.1,arith]
      · simp only [Shape.first,Shape.n,b.1,pair]
    contradiction
  contradiction

end Makoto.S1.Woven
