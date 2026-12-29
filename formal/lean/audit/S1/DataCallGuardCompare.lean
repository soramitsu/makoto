import DataCallScanBytes

/-! The two ordinary data steps of a guarded call. An inequality yielding
    true or equality yielding false, immediately read by If, establishes that
    the original two slots still contain distinct live values. -/
namespace Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView.Guard
open Schema Goal
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable {p : Program} {s : State} {m t : Store} {i j h : Nat} {x : Value}
  {yes no : Block} {d : Change} {f : Func} {st : Static.St}

def Distinct (m : Store) (i j : Nat) : Prop :=
  ∃ x y, m.locals[i]? = some x ∧ m.locals[j]? = some y ∧
    x.live = true ∧ y.live = true ∧ x ≠ y

def Test (m : Store) (i j h : Nat) (positive : Bool) : Prop :=
  m.locals[h]? = some (bit positive) → Distinct m i j

def compare (h i j : Nat) (positive : Bool) :=
  StmtKind.Let h (.Binary (if positive then .Ne else .Eq) (.Copy i) (.Copy j))

theorem copied (got : readOperand m (.Copy i) = some (x,t)) :
    t = m ∧ m.locals[i]? = some x ∧ x.live = true := by
  simp only [readOperand,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,Prod.mk.injEq] at got
  obtain ⟨_,read,_,_,rfl,rfl⟩ := got
  letI : Meaning := ⟨fun _ _ => .unit,fun _ _ => False⟩
  exact ⟨rfl,loadSlot read⟩

theorem compared {positive : Bool} (left : i ≠ h) (right : j ≠ h)
    (ok : perform p s (compare h i j positive) = .ok d) :
    d.advice = {} ∧ Test d.data.live.store i j h positive := by
  simp only [perform,compare,inside,Full.perform,compute,bindOk,mustOk,reqOk,pureOk,
    Prod.exists,Prod.mk.injEq] at ok
  obtain ⟨_,_,_,_,_,⟨_,_,⟨x,_,a,y,_,b,v,op,rfl,rfl⟩,_,put,rfl⟩,rfl⟩ := ok
  obtain ⟨rfl,first,live⟩ := copied a
  obtain ⟨rfl,second,alive⟩ := copied b
  letI : Meaning := ⟨fun _ _ => .unit,fun _ _ => False⟩
  have wrote := (assignSlot put).2
  refine ⟨rfl,fun pos => ⟨x,y,(Static.slotNe wrote left).trans first,
    (Static.slotNe wrote right).trans second,live,alive,?_⟩⟩
  have eq : v = bit positive := Option.some.inj ((Static.slotEq wrote).symm.trans pos)
  intro same
  subst y v
  cases positive <;>
    simp [binary,require,Bind.bind,Except.bind,pure,Except.pure,(sameTrue x x).mpr rfl] at op <;>
    split at op <;> cases op

theorem branch (ok : perform p s (.If (.Copy h) yes no) = .ok d) :
    ∃ b, d.advice = {condition := b} ∧ s.live.store.locals[h]? = some (bit b) ∧
      d.data.live.store = s.live.store := by
  simp only [perform,inside,Full.perform,Full.branch,bindOk,mustOk,reqOk,pureOk,Prod.exists] at ok
  obtain ⟨_,_,_,_,_,⟨x,_,read,body⟩,rfl⟩ := ok
  split at body <;> try contradiction
  rename_i b u hit
  cases hit
  obtain ⟨rfl,slot,_⟩ := copied read
  simp only [pureOk] at body
  cases body
  exact ⟨b,rfl,slot,rfl⟩

def Word (f : Func) (i : Nat) : Prop :=
  ∃ d, f.locals[i]? = some d ∧ d.ty = .Int .Usize

def claim (i j : Nat) : Term :=
  .bin .ne (.var (.free i (.Int .Usize))) (.var (.free j (.Int .Usize)))

private theorem observed (model : Static.Models p f st m) (word : Word f i)
    (slot : m.locals[i]? = some x) (live : x.live = true) (args : List Arg) :
    ∃ v, x = number v .Usize ∧ valuation f m args (.free i (.Int .Usize)) = Image.int v := by
  obtain ⟨d,decl,ty⟩ := word
  have valid := model.typed i _ d slot decl
  rw [ty] at valid
  cases valid with
  | gap => simp [empty,Value.live,Value.every,filled] at live
  | number =>
    refine ⟨_,rfl,?_⟩
    have lt := (List.getElem?_eq_some_iff.mp decl).choose
    simp [valuation,lt,slot,read]

theorem trueAt [Meaning] (model : Static.Models p f st m) (a : Word f i) (b : Word f j)
    (diff : Distinct m i j) (args : List Arg) : (claim i j).holds p (valuation f m args) := by
  obtain ⟨x,y,first,second,live,alive,ne⟩ := diff
  obtain ⟨u,rfl,one⟩ := observed model a first live args
  obtain ⟨v,rfl,two⟩ := observed model b second alive args
  simp only [claim,Term.holdsNe,Term.valVar,one,two]
  intro eq
  cases eq
  exact ne rfl

#print axioms compared
#print axioms branch
#print axioms trueAt
end Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView.Guard
