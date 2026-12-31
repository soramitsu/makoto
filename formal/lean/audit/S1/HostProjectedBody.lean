import HostProjectedResult

/-! A checked block cannot run out of fresh identities before the
    evaluator runs out of fuel. The proof follows its actual window. -/
namespace Makoto.S1.HostReserve.Projected
open Schema Raw Full HostLive
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {st mid u : Static.St} {s h t : Store}
    {k : StmtKind} {dst i fresh : Nat} {q : Schema.Place} {o : Schema.Operand}

open StaticBox.Lap.Nested
open StaticBox HostBox
variable {obs : Machine.Obs} {a : Request obs} {m z : HostBox.Memory obs}
    {site fuel tick fid : Nat} {loc : Schema.Span} {x next : Window}
    {bytes : List UInt8} {code : Block}

theorem body (decl : Calls.declared p f = true)
    (checked : scan p f st code = true) (h : Context p f a st m)
    (pos : machine.rest x = code) (stock : fuel ≤ m.stock.length) (tick : Nat) :
    Complete p f a code x m fuel tick
      (drive machine (engine obs a.oracle) p f a.budget fuel (Across.point a.fid x [] [] tick) m) := by
  induction code generalizing st x m fuel tick with
  | nil => contradiction
  | cons stmt tail ih =>
    obtain ⟨op,site,loc⟩ := stmt
    obtain ⟨next,found,rest⟩ := Series.head pos
    cases fuel with
    | zero =>
      rw [drive]
      exact Complete.limit (.inl (Nat.zero_lt_succ _))
    | succ fuel =>
      by_cases room : tick < a.budget.steps
      · cases tail with
        | nil =>
          rw [scan] at checked
          obtain ⟨ans,run,ticks,len,typed⟩ :=
            returnStep h decl found room checked fuel
          rw [run]
          exact Complete.done ticks len typed
        | cons item tail =>
          rw [scan] at checked
          split at checked <;> try contradiction
          rename_i u valid
          rcases h.act decl (by omega) valid site loc with
            ⟨bad,reject⟩ | ⟨z,ran,after,plan⟩
          · rw [badStep (a := a) found room reject f fuel]
            exact Complete.bounds (n := 0) ⟨Nat.zero_lt_succ _,room⟩
              (.here _ _) h rfl found bad reject
          obtain ⟨used,go,state,driveStep⟩ := resume after found room ran plan a.fid fuel
          rw [driveStep]
          exact (ih checked after rest (by omega) (tick+1)).more go state _
      have expired : spent machine a.budget (Across.point a.fid x [] [] tick) = true := by
        simp [spent,Across.point,found,Nat.le_of_not_gt room]
      rw [drive]
      simp only [expired,if_true]
      exact Complete.limit (.inr (by rw [List.length_cons]; omega))

#print axioms body
end Makoto.S1.HostReserve.Projected
