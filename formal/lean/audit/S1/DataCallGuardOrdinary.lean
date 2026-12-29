import DataCallGuardWait

/-! An unguarded instruction enters plain code. Returning to a saved
    caller recovers its own path fact at the original depth. -/
namespace Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView.Guard
open Schema Goal
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable {p : Program} {sites : List Site} {fid : Nat} {x : Stmt}
  {m : Store} {c : Config Window} {a : Advice} {b : Budget}

def Allowed (p : Program) (sites : List Site) (fid : Nat) : Raw.Op → Prop
  | .enter block => Code p sites fid .plain block
  | .loop l => Code p sites fid .plain l.head ∧ Code p sites fid .plain l.body
  | .call i _ _ block => Code p sites i .plain block
  | _ => True

theorem invoking {i : Nat} {lock : Bool} (all : All p sites) :
    Allowed p sites fid (invoke p a i lock) := by
  unfold invoke
  split
  · trivial
  · split
    · trivial
    · rename_i f here
      split
      · exact all _ _ _ here (by assumption)
      · split <;> trivial

theorem planned (all : All p sites)
    (seen : ∀ code ∈ children x.kind, Code p sites fid .plain code) :
    Allowed p sites fid (plan p a x) := by
  have atoms : Allowed p sites fid (atom a) := by unfold atom; split <;> trivial
  obtain ⟨kind,site,span⟩ := x
  cases kind <;> simp only [plan] <;> try (first | exact atoms | trivial)
  case Call dst callee args ghosts => cases callee; exact invoking all
  case WithLock => exact invoking all
  case If =>
    simp only [children,List.forall_mem_cons] at seen
    split
    · trivial
    · split
      · exact seen.1
      · exact seen.2.1
  case Switch =>
    simp only [children] at seen
    split
    · trivial
    · split
      · rename_i arm here
        exact seen _ (List.mem_map_of_mem (List.mem_of_getElem? here))
      · trivial
  case While =>
    simp only [children,List.forall_mem_cons] at seen
    exact ⟨seen.1,seen.2.1⟩
  all_goals split <;> (try split) <;> first | exact atoms | trivial

theorem acting {op : Raw.Op} {f : Func} {s : State}
    (stack : Stack p sites c.live.fid c.live.stack)
    (other : Saved p sites f b (act machine b c op).state s c.saved)
    (height : (act machine b c op).state.saved.length = s.saved.length)
    (can : Allowed p sites c.live.fid op) :
    InvAt p sites f b (act machine b c op).state s := by
  cases op <;> simp only [act] at other height ⊢ <;> try exact ⟨safe stack,other⟩
  case enter => exact ⟨safe (cons.mpr ⟨can,stack⟩),other⟩
  case loop => exact ⟨safe (cons.mpr ⟨can,stack⟩),other⟩
  case jump =>
    split at *
    · exact ⟨safe (jump stack (by assumption)),other⟩
    · exact ⟨safe stack,other⟩
  case call =>
    by_cases full : c.saved.length + 1 ≥ b.depth <;> simp only [full,↓reduceIte] at other height ⊢
    · exact ⟨safe stack,other⟩
    · exact ⟨safe (opened can),stackSaved.mpr ⟨fun _ _ _ _ _ _ => safe stack,other⟩⟩
  case ret =>
    split at *
    · exact ⟨safe stack,other⟩
    · rename_i caller more frames
      rw [frames] at other height
      obtain ⟨now,rest⟩ := stackSaved.mp other
      exact ⟨resumed now height,rest⟩

#print axioms acting
#print axioms planned
end Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView.Guard
