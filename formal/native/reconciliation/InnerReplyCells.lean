import InnerReplyRequests
namespace NiuePay.InnerReplies
open OperandPlan OperandSites OperandMachine OperandEntry OperandCorpus InnerPlain ExecutionHelpers
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 65536
noncomputable section

def check (v : Mode) (g : Bool) : Formula → Bool
  | .helper rule => valid fromSail rule && InnerBuiltin.accepted .direct rule
  | .scalar shape =>
    if v = .it then InnerGuarded.matchScalar .it shape else simple shape
  | .writes t => checkedTrace (requests v) g t
  | other => atom g other

def fits (g : Bool) (v : Mode) (p : Program) :=
  p.1.all (fun s => checkedTrace (requests v) g s.t) && p.2.all (check v g)

theorem scalarGate (v : Mode) (g : Bool) (shape : Scalar.Shape)
    (h : check v g (.scalar shape) = true) : shape.guard = .any := by
  rw [check] at h
  split at h
  · unfold InnerGuarded.matchScalar at h
    split at h <;> first | assumption | contradiction
  · unfold simple at h
    split at h <;> first | assumption | contradiction

theorem complete (v : Mode) (s : Site) (r : Registers)
    (ok : fits s.gated v s.program = true) (h : requirements r v) : atCall s r := by
  intro yes
  simp only [fits,Bool.and_eq_true,List.all_eq_true] at ok
  have prep (t : ExecutionWrites.Trace) := active r (requests v) (verified r v h) s.gated yes t
  have locals := fun p hp => prep p.t (ok.1 p hp)
  have assigned := fun t ht => prep t (ok.2 (.writes t) ht)
  have enter : admissible (context sail false r) s.program := by
    refine ⟨fun p hp => (locals p hp).1,?_⟩
    intro f hf
    have pass := ok.2 f hf
    cases f with
    | base | dimension => trivial
    | writes t => exact (assigned t hf).1
    | helper rule =>
      obtain ⟨valid,allow⟩ := Bool.and_eq_true_iff.mp pass
      exact ⟨valid,InnerBuiltin.ready .direct r trivial rule valid allow⟩
    | scalar shape => rw [OperandPlan.ready,scalarGate _ _ _ pass]; rfl
  refine ⟨enter,?_,?_,?_⟩
  · exact ⟨fun p hp => (locals p hp).2,fun t ht => (assigned t ht).2⟩
  · intro hs
    have no := ok.2 _ hs
    rw [check] at no
    split at no
    · have := InnerGuarded.simdCase .it no
      contradiction
    · rw [noSIMD] at no
      contradiction
  · intro hs
    have no := ok.2 _ hs
    rw [check] at no
    split at no
    · subst v
      exact h
    · rw [noIT] at no
      contradiction

abbrev Profile := List (Bool × Mode)

def validRows : List Program → List Profile → Bool
  | [],[] => true
  | p::ps,b::bs => b.all (fun q => fits q.1 q.2 p) && validRows ps bs
  | _,_ => false

theorem row (ps : List Program) (bs : List Profile) (h : validRows ps bs = true)
    (i : Nat) (b : Profile) (p : Program) (hp : ps[i]? = some p) (hb : bs[i]? = some b)
    (v : Mode) (g : Bool) (m : (g,v) ∈ b) : fits g v p = true := by
  induction ps generalizing bs i with
  | nil => simp at hp
  | cons a xs ih =>
    cases bs with
    | nil => simp at hb
    | cons c ys =>
      rw [validRows,Bool.and_eq_true] at h
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero,Option.some.injEq] at hp hb
        subst a c
        exact List.all_eq_true.mp h.1 _ m
      | succ i => exact ih ys h.2 i hp hb

theorem available (bs : List Profile) (ok : validRows programs bs = true)
    (s : Site) (b : Profile) (v : Mode) (r : Registers)
    (atIndex : bs[s.index.val]? = some b) (member : (s.gated,v) ∈ b)
    (okMode : requirements r v) : atCall s r := by
  have bound : s.index.val < programs.length := by rw [OperandCorpus.size]; exact s.index.isLt
  have hit : programs[s.index.val]? = some s.program := List.getElem?_eq_getElem bound
  exact complete v s r (row _ _ ok _ _ _ hit atIndex v _ member) okMode

def entry (es : List InnerPaths.Event) : Mode → Prop
  | .width => InnerBuiltin.matchesPath es .sve
  | _ => True

def condition (r : Registers) : Mode → Prop
  | .width => True
  | v => requirements r v

theorem reached {σ : Type} (m : InnerPaths.Machine σ) (s t : InnerPaths.Store σ)
    (es : List InnerPaths.Event) (r : Registers) (word : m.lengths.word = r.word.toNat)
    (v : Mode) (known : entry es v) (ok : InnerPaths.source m es s = .ok t)
    (extra : condition r v) : requirements r v := by
  cases v with
  | width => exact InnerBuiltin.required m s t es r word .sve known ok trivial
  | _ => exact extra

#print axioms reached
#print axioms scalarGate
#print axioms complete
#print axioms row
#print axioms available
end
end NiuePay.InnerReplies
