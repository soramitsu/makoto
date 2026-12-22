import CoreVCMixedCut

/-! A loop revisits its test only after a strict decrease. At each
visit its head and body may have a different sufficient budget, even
for a self-call on the same path. The derivation supplies one bound
for all nested calls and loops along the actual terminating path. -/
namespace Makoto.S1.CoreVC.Calls.Mixed
open Bridge Bridge.Emit
open Loop (Cycle Related cut_scope expressions proven chained guard_scope guard_live back_edge)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

variable {ds : Schema.Program} {r : Rank} {i N n : Nat} {start : State}
  {f : Schema.Func} {w : Cycle} {p : Cursor} {q : Report}

theorem cycle_sound (sub : Verifies ds r i N start f n)
    (done : compileWhile f n (generate ds r i f n) w p = some q) :
    Rec.Progress f start n
      (fun d m => iterate (execute (dispatch ds N d) f d m) w d) p q := by
  rw [compileWhile] at done
  obtain ⟨plainTest,done⟩ := guard_ok done
  obtain ⟨entry,read,done⟩ := Option.bind_eq_some_iff.mp done
  obtain ⟨fresh,reset,done⟩ := Option.bind_eq_some_iff.mp done
  obtain ⟨inv,assumeInv,done⟩ := Option.bind_eq_some_iff.mp done
  obtain ⟨old,prior,done⟩ := Option.bind_eq_some_iff.mp done
  obtain ⟨head,guardCode,done⟩ := Option.bind_eq_some_iff.mp done
  obtain ⟨v,cond,done⟩ := Option.bind_eq_some_iff.mp done
  obtain ⟨back,bodyCode,done⟩ := Option.bind_eq_some_iff.mp done
  obtain ⟨kept,post,done⟩ := Option.bind_eq_some_iff.mp done
  obtain ⟨now,later,done⟩ := Option.bind_eq_some_iff.mp done
  cases done
  let before := fresh.learn inv
  have heads := sub guardCode
  have bodies := sub bodyCode
  have initScope (sc : Scoped p.path) : Scoped before.path :=
    extend (cut_scope reset sc) (expressions (cut_scope reset sc) assumeInv).1
  have prefix0 := extends_cut reset
  refine ⟨prefix0.trans heads.prior,?_,?_⟩
  · intro sc
    have scope := heads.scope (initScope sc)
    exact guard_scope (bit := false) scope (source scope cond).1
  intro s ρ sc valid frame real original
  have ok := proven valid
  have initial := ((expressions sc read).2 real).1.mpr (chained ok.start real)
  have beforeScope := initScope sc
  have headScope := heads.scope beforeScope
  obtain ⟨sv,truth⟩ := source headScope cond
  have takenScope := guard_scope (bit := true) headScope sv
  have finishScope := bodies.scope takenScope
  have all : ∀ u, Frame f u → Preserves f s u → Related (mark f n w) s u → TrueAt u none w.invs →
      ∃ t σ ticks, (∀ d m k, ticks ≤ d → n ≤ m → ticks ≤ k →
          iterate (execute (dispatch ds N d) f d m) w k u = some t) ∧
        Frame f t ∧ Preserves f s t ∧
        Realizes (head.out.learn [.eq v (.bool false)]).path t σ ∧ PrefixValues p.path ρ σ := by
    intro u
    induction u using (Tuple.wellFounded Loop.value w.rank).induction with
    | h u ih =>
      intro fit saved related holds
      obtain ⟨μ,current,bound⟩ := refresh reset sc real related fit
      have facts := ((expressions (cut_scope reset sc) assumeInv).2 current).1.mp holds
      have live : Realizes before.path u μ := learn current facts
      obtain ⟨t,σ,h,exec,typed,preserved,active,same⟩ :=
        heads.safe beforeScope ok.guardGoals fit live
          (fun j hj => (saved j hj).trans (original j hj))
      have keep : Preserves f s t := fun j hj => (preserved j hj).trans (saved j hj)
      have test := truth active
      rcases plain_fit typed plainTest test with zero | one
      · have retained : PrefixValues p.path ρ σ := fun j hj =>
          (bound j hj).trans (same j (Nat.lt_of_lt_of_le hj prefix0.length_le))
        refine ⟨t,σ,h+1,?_,typed,keep,guard_live (bit := false) active zero,retained⟩
        intro d m k enough budget visits
        cases k with
        | zero => omega
        | succ k =>
          rw [iterate]
          simp [exec d m (by omega) budget,test,zero]
      · have entered := guard_live (bit := true) active one
        obtain ⟨z,τ,b,runBody,typed',preserved',final,stable⟩ :=
          bodies.safe takenScope ok.bodyGoals typed entered
            (fun j hj => (keep j hj).trans (original j hj))
        have values : PrefixValues before.path μ τ := fun j hj =>
          (same j hj).trans (stable j (Nat.lt_of_lt_of_le hj heads.prior.length_le))
        obtain ⟨restored,decreased⟩ :=
          back_edge ok beforeScope finishScope prior post later live final values
        have next : Preserves f s z := fun j hj => (preserved' j hj).trans (keep j hj)
        have carried := advance related
          (exec (max h b) n (Nat.le_max_left _ _) (Nat.le_refl _))
          (runBody (max h b) n (Nat.le_max_right _ _) (Nat.le_refl _))
        obtain ⟨out,env,ticks,repeatRun,ens⟩ := ih z decreased typed' next carried restored
        refine ⟨out,env,max (max h b) ticks + 1,?_,ens⟩
        intro d m k enough budget visits
        cases k with
        | zero => omega
        | succ k =>
          rw [iterate]
          simp [exec d m (by omega) budget,test,one,runBody d m (by omega) budget,
                guard,repeatRun d m k (by omega) budget (by omega)]
  obtain ⟨t,σ,ticks,ran,out⟩ := all s frame (fun _ _ => rfl) (Related.refl _ _) initial
  exact ⟨t,σ,ticks,fun d m enough budget => ran d m d enough budget enough,out⟩

#print axioms cycle_sound
end Makoto.S1.CoreVC.Calls.Mixed
