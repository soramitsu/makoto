import BorrowSequence

/-! Conditions for a block mention the projected arguments, the rank
and the continuation at a predicted return. The program precondition
contains only the independent typed source domain. Every restoration
and every call in a successful run is justified in the proof of wp. -/
namespace Makoto.S1.Loans.Nested.Borrow.Sequence
set_option maxHeartbeats 4000000

def generate (i : Nat) : Block → Body
  | .done xs => emit i xs finish
  | .call xs n p rest => emit i xs (.seq (p.code ⟨i,n⟩) (generate i rest))

def routine (d : Env) (i : Nat) (f : Proc) : Fn where
  pre u := ∃ s, u = some s ∧ Starts d.toWorld f s
  body := generate i (d.code i)
  total := true
  post u w v := ∃ s t, u = some s ∧ w = some t ∧ v = .unit ∧ Final d i f s t

def program (d : Env) : Environment where
  lookup i := ((d.lookup i).map (routine d i)).getD missing
  order := measureOrder (fun caller => d.rank caller.1)

def acceptsCall (d : Env) (i : Nat) (f child : Proc) (p : Mixed.Plan) (s : Frame) :=
  decide (d.rank p.id < d.rank i) && targets (ctx d.toWorld f child) p s &&
    protects f.formals p && matchesFormals p.loans child.formals &&
    p.formals.all (fun j => child.parameters.contains j) && available child (arguments p s)

/-- Only used to test the continuation. Runtime uses Mixed.prepare and
Mixed.finish. Soundness derives their success from typed call results. -/
def forecast (d : Env) (p : Mixed.Plan) (s : Frame) : Option Frame := do
  let out ← simulate d plain (d.rank p.id+1) p.id (arguments p s)
  restore out p.loans (Mixed.caller s p)

def conditions (d : Env) (i : Nat) (f : Proc) : Block → Frame → Prop
  | .done xs,s => (scan d.types f.slots f.formals xs s).isSome = true
  | .call xs _ p rest,s =>
    ∃ saved child, scan d.types f.slots f.formals xs s = some saved ∧
      d.lookup p.id = some child ∧ acceptsCall d i f child p saved = true ∧
      ∀ t, forecast d p saved = some t → conditions d i f rest t

def Covers (d : Env) :=
  ∀ i f, d.lookup i = some f → ∀ s, Starts d.toWorld f s → conditions d i f (d.code i) s

variable {d : Env} {i n : Nat} {f child : Proc} {p : Mixed.Plan}
  {s saved out t u original : Frame} {block : Block} {post : Post (Option Frame) Value}

theorem link (ok : d.lookup i = some f) : (program d).lookup i = routine d i f := by
  simp [program,ok]

theorem prepared (valid : Valid d.types f.slots s)
    (ok : acceptsCall d i f child p s = true) :
    d.rank p.id < d.rank i ∧ Checked (ctx d.toWorld f child) p s ∧
      protects f.formals p = true ∧ matchesFormals p.loans child.formals = true ∧
      Starts d.toWorld child (arguments p s) := by
  simp only [acceptsCall,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨small,bindings⟩,protectedSlots⟩,formals⟩,covered⟩,live⟩ := ok
  have check := checked bindings
  have entry := check.typed valid
  obtain ⟨all,needed⟩ := Bool.and_eq_true_iff.mp live
  refine ⟨small,check,protectedSlots,formals,entry,fun j mem => ?_,?_,?_⟩
  · exact Option.isSome_iff_exists.mp (List.all_eq_true.mp all j mem)
  · intro j miss
    exact check.bindings.2.untouched j
      (fun mem => miss (by simpa using List.all_eq_true.mp covered j mem))
  · intro j mem
    have h := List.all_eq_true.mp needed j mem
    split at h
    · exact ⟨_,_,‹_›⟩
    · contradiction

theorem predicted (target : d.lookup p.id = some child)
    (final : Final d p.id child (arguments p saved) out)
    (back : Return p saved out t) : forecast d p saved = some t := by
  simp only [forecast,final.replay target ordinary (Nat.lt_succ_self _),bind,Option.bind_some]
  exact back.completed.actions.restores

theorem wpCall (target : d.lookup p.id = some child)
    (small : d.rank p.id < d.rank i)
    (init : Mixed.prepare s p = some (Mixed.caller s p,arguments p s))
    (entry : Starts d.toWorld child (arguments p s))
    (resume : ∀ out, Final d p.id child (arguments p s) out →
      ∃ u, Mixed.finish p (Mixed.caller s p) out .unit = some u ∧
        wp (program d) (i,some original) (generate i block) post (some u)) :
    wp (program d) (i,some original) (.seq (p.code ⟨i,n⟩) (generate i block)) post (some s) := by
  have enter : p.enter (some s) = some (arguments p s) := by simp [Mixed.Plan.enter,init]
  rw [wp]
  refine ⟨show (p.enter (some s)).isSome = true by rw [enter]; rfl,?_⟩
  rintro _ rfl
  change wp (program d) _ (.seq (.call p.id p.enter p.resume) _) _ (some s)
  rw [wp,wp,enter,link target]
  refine ⟨⟨_,rfl,entry⟩,fun _ => ⟨rfl,small⟩,?_⟩
  rintro _ _ ⟨x,out,eq,rfl,rfl,done⟩
  cases eq
  obtain ⟨u,resumed,ok⟩ := resume out done
  have returnsOk : p.resume (some s) (some out) .unit = some u := resumed
  rw [returnsOk]
  refine ⟨rfl,?_⟩
  rintro _ rfl
  exact ok

theorem wpBlock (valid : Valid d.types f.slots s) (ok : conditions d i f block s)
    (complete : ∀ t, Valid d.types f.slots t → Returns f.formals s t →
      Steps d i f block s t → post (some t) (.ret .unit)) :
    wp (program d) (i,some original) (generate i block) post (some s) := by
  induction block generalizing s with
  | done xs =>
    obtain ⟨_,seen⟩ := Option.isSome_iff_exists.mp ok
    obtain ⟨ran,typed,kept⟩ := scanned valid seen i
    exact wpLocals ran (complete _ typed kept.returns (.done ran))
  | call xs site plan rest ih =>
    obtain ⟨saved,child,before,target,check,tail⟩ := ok
    obtain ⟨ran,typed,kept⟩ := scanned valid before i
    obtain ⟨small,bindings,protect,forms,entry⟩ := prepared typed check
    rw [generate]
    apply wpLocals ran
    apply wpCall target small bindings.bindings.1 entry
    intro out final
    obtain ⟨u,after,preserved,res⟩ :=
      respond bindings typed protect final.typed (final.returns.reindex forms)
    refine ⟨u,res.orders _ (.refl _),ih after (tail u (predicted target final res)) ?_⟩
    intro t valid keptTail walked
    exact complete t valid ((kept.returns.trans preserved).trans keptTail)
      (.call ran target small bindings entry final.steps res walked)

theorem allGoals (covered : Covers d) : AllGoals (program d) := by
  intro i state pre
  cases target : d.lookup i with
  | none => simp [program,target,missing] at pre
  | some f =>
    rw [link target] at pre ⊢
    obtain ⟨s,rfl,start⟩ := pre
    apply wpBlock start.valid (covered _ _ target s start)
    exact fun t valid kept steps => ⟨s,t,rfl,rfl,rfl,valid,kept,steps⟩

end Makoto.S1.Loans.Nested.Borrow.Sequence
