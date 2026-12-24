import BorrowControls

/-! Dispatch reborrows the second array element exclusively and the
first one shared. Both loans stay live while relay and fan project
further loans and put executes in a fourth frame. -/
namespace Makoto.S1.Loans.Nested.Borrow.Example
open Fixture

set_option maxHeartbeats 18000000
set_option maxRecDepth 32768

def forwarding : Proc :=
  ⟨[slot (.Struct 1),slot (.Struct 1)],[param 0 true,param 1 false],[0,1],[],[],
    some (0,⟨6,none,[],[param 0 true],[]⟩)⟩

def dispatcher (shared : Nat) : Proc :=
  ⟨[slot (.Array (.Struct 1) 2),slot (.Int .Usize),slot (.Int .Usize)],
    [param 0 true],[0],[],
    [(0,.bounds 1 (usize 1) ⟨0,[]⟩),(1,.bounds 2 (usize shared) ⟨0,[]⟩)],
    some (2,⟨7,none,[],[⟨0,⟨0,[.index 1]⟩,true,false⟩,⟨1,⟨0,[.index 2]⟩,false,false⟩],[]⟩)⟩

def extended (shared : Nat) : Graph :=
  ⟨types,[none,none,none,none,none,some (helper true),some (caller 2 2),
    some forwarding,some (dispatcher shared),some main],some 9⟩

def deep := (extended 0).world id

def payload (x y : Row) : Value := .record 1 [x.value,y.value]

def middle (x y u v : Row) : Frame
  | 0 => some (payload u v)
  | 1 => some (payload x y)
  | _ => none

def outerInput (x y u v : Row) : Frame
  | 0 => some (.array [payload x y,payload u v])
  | _ => none

theorem sameTable {d e : World} {s : Frame} {f : Proc}
    (eq : d.types = e.types) (h : Starts d f s) : Starts e f s :=
  ⟨by rw [←eq]; exact h.valid,h.live,h.vacant,h.positive⟩

theorem payloadShape {v : Value} (ok : Typed types (.Struct 1) v) :
    ∃ x y, v = payload x y := by
  obtain ⟨_,_,rfl,left,right⟩ :=
    components (decl := pairs) (a := leftField) (b := rightField) rfl rfl ok
  obtain ⟨x,rfl⟩ := row left
  obtain ⟨y,rfl⟩ := row right
  exact ⟨x,y,rfl⟩

theorem forwardingInputs {s : Frame} (start : Starts deep forwarding s) :
    ∃ x y u v, s = middle x y u v := by
  obtain ⟨a,first⟩ := start.live 0 (by decide)
  obtain ⟨b,second⟩ := start.live 1 (by decide)
  obtain ⟨u,v,rfl⟩ := payloadShape (start.valid 0 (.Struct 1) _ rfl first)
  obtain ⟨x,y,rfl⟩ := payloadShape (start.valid 1 (.Struct 1) _ rfl second)
  refine ⟨x,y,u,v,?_⟩
  funext i
  match i with
  | 0 => exact first
  | 1 => exact second
  | _+2 => exact start.vacant _ (by simp [forwarding])

theorem dispatchInputs {s : Frame} (start : Starts deep (dispatcher 0) s) :
    ∃ x y u v, s = outerInput x y u v := by
  obtain ⟨a,first⟩ := start.live 0 (by decide)
  have ok : Typed types (.Array (.Struct 1) 2) a := start.valid 0 _ _ rfl first
  cases ok with
  | @array _ _ xs len each =>
    match xs with
    | [a,b] =>
      obtain ⟨x,y,rfl⟩ := payloadShape (each a (by simp))
      obtain ⟨u,v,rfl⟩ := payloadShape (each b (by simp))
      refine ⟨x,y,u,v,?_⟩
      funext i
      cases i with
      | zero => exact first
      | succ => exact start.vacant _ (by simp [dispatcher])
    | [] | [_] | _::_::_::_ => simp at len

theorem deepCovered : Covers deep := by
  intro i f lookup s init
  match i with
  | 5 =>
    cases lookup
    exact helperOK (copy := true) (sameTable (d := deep) rfl init)
  | 6 =>
    cases lookup
    obtain ⟨x,y,rfl⟩ := callerInputs (copy := true) (sameTable (d := deep) rfl init)
    exact callOK true x y
  | 7 =>
    cases lookup
    obtain ⟨x,y,u,v,rfl⟩ := forwardingInputs init
    rfl
  | 8 =>
    cases lookup
    obtain ⟨x,y,u,v,rfl⟩ := dispatchInputs init
    rfl
  | 9 => cases lookup; rfl
  | 0 | 1 | 2 | 3 | 4 | _+10 => contradiction

theorem outerStart (shared : Nat) (x y u v : Row) :
    Starts ((extended shared).world id) (dispatcher shared) (outerInput x y u v) := by
  refine ⟨?_,?_,?_,by simp [dispatcher]⟩
  · intro i ty z decl haveV
    cases i with
    | zero =>
      cases decl
      cases haveV
      refine .array rfl ?_
      intro z hz
      rcases List.mem_cons.mp hz with rfl | h
      · exact (start true 2 2 x y).valid 0 (.Struct 1) _ rfl rfl
      cases List.mem_singleton.mp h
      exact (start true 2 2 u v).valid 0 (.Struct 1) _ rfl rfl
    | succ => contradiction
  · intro i mem
    simp [dispatcher] at mem
    subst i
    exact ⟨_,rfl⟩
  · intro i miss
    cases i with
    | zero => exact False.elim (miss List.mem_cons_self)
    | succ => rfl

theorem dispatchOutput (x y u v : Row) :
    ∃ t, Result deep 8 (dispatcher 0) (outerInput x y u v) t ∧
      t 0 = some (.array [payload x y,output true u v]) ∧
      ∀ out flow g, Run (strict deep) ((strict deep).lookup 8).body
        (some (outerInput x y u v)) out flow g →
        g ∧ (flow = .cut ∨ out = some t ∧ flow = .ret .unit) := by
  obtain ⟨_,t,result,_,safe,_,_⟩ :=
    (entire deepCovered).2.2 8 (dispatcher 0) rfl _ (outerStart 0 x y u v)
  refine ⟨t,result,?_,safe⟩
  let ordinary : Order := fun _ ls => ls
  have same : (interpret deep ordinary 4 8 (outerInput x y u v)).bind (· 0) =
      some (.array [payload x y,output true u v]) := by rfl
  obtain ⟨w,ran,got⟩ := Option.bind_eq_some_iff.mp same
  cases result.trace.exact (fun _ _ => .refl _) ran
  exact got

theorem noConflict : ¬ AllGoals (strict ((extended 1).world id)) := by
  apply reject (i := 8) (f := dispatcher 1) rfl (outerStart 1 sample sample sample sample)
  intro n
  cases n <;> rfl

end Makoto.S1.Loans.Nested.Borrow.Example
