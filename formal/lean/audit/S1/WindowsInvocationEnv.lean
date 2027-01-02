import WindowsSchedulePacket

/-! Instantiate the return generator with closed scalar terms. In
    particular, only exclusive parameters see the final store. Old
    observations still use the original arguments. Unsupported values
    have no term, so a reference to one cannot be rendered. -/
namespace Makoto.S1.Cooperative.Network.Typed.Fork.Invocation
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def literal : Post.Scalar → Goal.Term
  | .unit => .node .Unit .unit .nil
  | .bit b => if b then .yes else .no
  | .int n => .int n

def term (x : Raw.Full.Value) := (Post.read (Goal.image x)).map literal

def current (t : Store) : Goal.Sym := {cur := t.locals.map term}

def env (f : Func) (args : List Raw.Full.Value) (t : Store) (x : Raw.Full.Value) : Goal.Env :=
  ⟨Goal.present f (args.map term) (current t),args.map term,term x,[]⟩

def view (f : Func) (args : List Raw.Full.Value) (t : Store) (x : Raw.Full.Value) : Goal.View :=
  ⟨Goal.finals f (Goal.inputs args) t,Goal.inputs args,Goal.image x,fun _ => .unit⟩

variable [Goal.Meaning] {p : Schema.Program} {ρ : Goal.Valuation} {x : Raw.Full.Value}
    {a : Goal.Term} {args : List Raw.Full.Value} {t : Store} {f : Func}

theorem valueOf (ok : term x = some a) : a.val p ρ = Goal.image x := by
  obtain ⟨z,read,rfl⟩ := Option.map_eq_some_iff.mp ok
  rw [← Post.observed read]
  cases z with
  | unit | int => rfl
  | bit b => cases b <;> rfl

theorem initial {l : Nat} (hit : (args.map term)[l]? = some (some a)) :
    a.val p ρ = Goal.inputs args l := by
  rw [List.getElem?_map] at hit
  obtain ⟨v,h,seen⟩ := Option.map_eq_some_iff.mp hit
  simp only [Goal.inputs,h,Option.map_some,Option.getD_some]
  exact valueOf seen

theorem shows (p : Schema.Program) (ρ : Goal.Valuation) :
    Goal.Shows p ρ (env f args t x) (view f args t x) := by
  refine ⟨?_,fun _ _ hit => initial hit,fun _ hit => valueOf hit,?_⟩
  · intro l a hit
    simp only [env,Goal.present,List.getElem?_map,List.getElem?_zipIdx,
      Option.map_map,Nat.zero_add] at hit
    obtain ⟨v,atValue,h⟩ := Option.map_eq_some_iff.mp hit
    simp only [Function.comp_apply] at h
    simp only [view,Goal.finals]
    split at h <;> rename_i ex
    · rw [if_pos ex]
      simp only [current,Goal.Sym.at,List.getElem?_map] at h
      cases found : t.locals[l]? with
      | none => simp [found] at h
      | some a =>
        simp only [found,Option.map_some,Option.join_some] at h
        simp only [Goal.slot,found,Option.getD_some]
        exact valueOf h
    · rw [if_neg ex]
      simp only [Goal.inputs,atValue,Option.map_some,Option.getD_some]
      exact valueOf h
  · intro i a hit
    contradiction

#print axioms valueOf
#print axioms initial
#print axioms shows
end Makoto.S1.Cooperative.Network.Typed.Fork.Invocation
