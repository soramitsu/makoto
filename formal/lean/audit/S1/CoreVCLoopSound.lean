import CoreVCLoopFacts

/-! Well-founded induction at a real loop cut. Each revisit uses the
original entry valuation together with the current concrete store.
No valuation for a later visit is supplied by the caller. -/
namespace Makoto.S1.CoreVC.Loop
open Bridge Bridge.Emit
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

variable {f : Schema.Func} {w : Cycle} {n : Nat} {p : Cursor} {q : Report}

theorem loop_sound (done : compileWhile f n w p = some q) :
    Safe f n (fun m d => iterate f m w d) p q := by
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
  have heads := block_sound f n guardCode
  have bodies := block_sound f n bodyCode
  have start (sc : Scoped p.path) : Scoped before.path :=
    extend (cut_scope reset sc) (expressions (cut_scope reset sc) assumeInv).1
  refine ⟨?_,?_⟩
  · intro sc
    have scope := heads.scope (start sc)
    exact guard_scope (bit := false) scope (source scope cond).1
  intro s ρ sc valid frame real
  have ok := proven valid
  have initial := ((expressions sc read).2 real).1.mpr (chained ok.start real)
  have beforeScope := start sc
  have headScope := heads.scope beforeScope
  obtain ⟨sv,truth⟩ := source headScope cond
  have takenScope := guard_scope (bit := true) headScope sv
  have finishScope := bodies.scope takenScope
  have all : ∀ u, Frame f u → Preserves f s u → Related (mark f n w) s u → TrueAt u none w.invs →
      ∃ t σ ticks, (∀ m d, n ≤ m → ticks ≤ d → iterate f m w d u = some t) ∧
        Frame f t ∧ Preserves f s t ∧
        Realizes (head.out.learn [.eq v (.bool false)]).path t σ := by
    intro u
    induction u using (Tuple.wellFounded value w.rank).induction with
    | h u ih =>
      intro fit saved related holds
      obtain ⟨μ,current⟩ := refresh reset sc real related fit
      have facts := ((expressions (cut_scope reset sc) assumeInv).2 current).1.mp holds
      have live : Realizes before.path u μ := learn current facts
      obtain ⟨t,σ,exec,typed,preserved,active,same⟩ :=
        heads.safe beforeScope ok.guardGoals fit live
      have keep : Preserves f s t := fun j h => (preserved j h).trans (saved j h)
      have test := truth active
      rcases plain_fit typed plainTest test with zero | one
      · refine ⟨t,σ,1,?_,typed,keep,guard_live (bit := false) active zero⟩
        intro m d budget enough
        cases d with
        | zero => omega
        | succ d => rw [iterate]; simp [exec m budget,test,zero]
      · have entered := guard_live (bit := true) active one
        obtain ⟨z,τ,runBody,typed',preserved',final,stable⟩ :=
          bodies.safe takenScope ok.bodyGoals typed entered
        have values : PrefixValues before.path μ τ := fun j h =>
          (same j h).trans (stable j (Nat.lt_of_lt_of_le h heads.prior.length_le))
        obtain ⟨restored,decreased⟩ :=
          back_edge ok beforeScope finishScope prior post later live final values
        have next : Preserves f s z := fun j h => (preserved' j h).trans (keep j h)
        have carried := advance related (exec n (Nat.le_refl _)) (runBody n (Nat.le_refl _))
        obtain ⟨out,env,ticks,repeatRun,ens⟩ := ih z decreased typed' next carried restored
        refine ⟨out,env,ticks+1,?_,ens⟩
        intro m d budget enough
        cases d with
        | zero => omega
        | succ d =>
          rw [iterate]
          simp [exec m budget,test,one,runBody m budget,guard,
            repeatRun m d budget (Nat.le_of_succ_le_succ enough)]
  exact all s frame (fun _ _ => rfl) (Related.refl _ _) initial

theorem step_sound {a : Segment} (done : compileStep f n a p = some q) :
    Safe f n (fun m d => step f m d a) p q := by
  cases a with
  | cycle w => exact loop_sound done
  | straight a =>
    have h := block_sound f n (code := [a]) done
    refine ⟨h.scope,?_⟩
    intro s ρ sc valid frame real
    obtain ⟨t,σ,run,fit,keep,endLive,_⟩ := h.safe sc valid frame real
    exact ⟨t,σ,0,fun m _ budget _ => run m budget,fit,keep,endLive⟩

theorem program_sound {program : List Segment} (done : compile f n program p = some q) :
    Safe f n (fun m d => run f m d program) p q := by
  induction program generalizing p q with
  | nil =>
    cases done
    refine ⟨id,?_⟩
    intro s ρ _ _ fit real
    exact ⟨s,ρ,0,fun _ _ _ _ => rfl,fit,fun _ _ => rfl,real⟩
  | cons a rest ih =>
    rw [compile] at done
    obtain ⟨head,first,done⟩ := Option.bind_eq_some_iff.mp done
    obtain ⟨tail,later,done⟩ := Option.bind_eq_some_iff.mp done
    cases done
    have h := step_sound first
    have t := ih later
    refine ⟨fun sc => t.scope (h.scope sc),?_⟩
    intro s ρ sc valid fit real
    obtain ⟨v,w⟩ := valid_parts valid
    obtain ⟨u,σ,i,before,typed,keep,active⟩ := h.safe sc v fit real
    obtain ⟨z,τ,j,after,typed',keep',final⟩ := t.safe (h.scope sc) w typed active
    refine ⟨z,τ,max i j,?_,typed',fun k hk => (keep' k hk).trans (keep k hk),final⟩
    intro m d budget enough
    rw [run,before m d budget (Nat.le_trans (Nat.le_max_left _ _) enough)]
    exact after m d budget (Nat.le_trans (Nat.le_max_right _ _) enough)

#print axioms loop_sound
#print axioms program_sound
end Makoto.S1.CoreVC.Loop
