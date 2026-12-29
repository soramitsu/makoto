import DataErasedMatchCalls
import DataCallExtend

/-! Retain a named set of executable functions, then project the
    static ghost slots in every retained body. No declaration index
    changes. Exact types, constants, fields, argument and result layouts
    are preserved. A disabled body cannot become an intrinsic. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

def retain (p : Program) (keep : Nat → Bool) : Program :=
  {p with fns := p.fns.zipIdx.map fun (f,i) =>
    if keep i then f else {f with body := none,intrinsic := none}}

def layout (f : Func) : Func := {f with body := f.body.map (·.map slotOf)}

def table (p : Program) : Program := {p with fns := p.fns.map layout}

variable {p : Program} {keep : Nat → Bool} {i : Nat} {f : Func}

theorem retained (p : Program) (keep : Nat → Bool) : Calls.Extend.Agrees (retain p keep) p := by
  refine ⟨rfl,rfl,fun j => ?_⟩
  simp only [retain,List.getElem?_map,List.getElem?_zipIdx,Option.map_map,Nat.zero_add]
  cases p.fns[j]? with
  | none => exact .inl rfl
  | some g =>
    cases found : keep j with
    | true => left; simp [found]
    | false => right; exact ⟨g,rfl,by simp [found]⟩

theorem selected (index : p.fns[i]? = some f) (enabled : keep i = true) :
    (retain p keep).fns[i]? = some f := by
  simp [retain,List.getElem?_zipIdx,index,enabled]

theorem indexed (p : Program) (i : Nat) :
    (table p).fns[i]? = p.fns[i]?.map layout := by
  simp [table]

theorem original (enabled : (retain p keep).fns[i]? = some f)
    (body : f.body.isSome = true) : p.fns[i]? = some f := by
  rcases (retained p keep).slot i with same|⟨_,_,off⟩
  · exact same.symm.trans enabled
  · rw [off] at enabled
    cases enabled
    contradiction

theorem restored (atSlot : (table p).fns[i]? = some f) :
    ∃ g, p.fns[i]? = some g ∧ f = layout g := by
  rw [indexed] at atSlot
  obtain ⟨g,idx,rfl⟩ := Option.map_eq_some_iff.mp atSlot
  exact ⟨g,idx,rfl⟩

theorem fitsEq (p : Program) : fits (table p) = fits p := by
  funext holes n
  induction n with
  | zero => funext ty v; rw [fits,fits]
  | succ n ih =>
    funext ty v
    unfold fits
    split <;> try rfl
    all_goals
      rename_i eq
      first | cases eq | rename_i h; cases h
      simp only [ih] <;> rfl

theorem sliceEq (p : Program) : Calls.slices (table p) = Calls.slices p := by
  funext n
  induction n with
  | zero => funext ty; cases ty <;> rfl
  | succ n ih =>
    funext ty
    cases ty <;> try rfl
    simp only [Calls.slices,ih];rfl

theorem lendEq (p : Program) : Calls.lend (table p) = Calls.lend p := by
  have step : Calls.pass (table p) = Calls.pass p := by
    funext slice store k mode arg
    cases mode <;> cases arg <;> rfl
  funext test store k params args
  induction params generalizing args k store with
  | nil => cases args <;> rfl
  | cons param params ih =>
    cases args with
    | nil => rfl
    | cons a args => simp only [Calls.lend,step,ih]

theorem typedEq (p : Program) (g : Func) :
    typed (table p) (layout g) = typed p g := by
  funext s
  simp only [typed,fitsEq];rfl

#print axioms retained
#print axioms restored
#print axioms fitsEq
#print axioms lendEq
end Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table
