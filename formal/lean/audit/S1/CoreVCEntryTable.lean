import CoreVCEntry

/-! Isolate the entry from scalar VC generation. The only edited record
is the unit entry. In both tables the numeric body reader returns none at
that index. Hence a scalar call at any depth executes identically. -/
namespace Makoto.S1.CoreVC.Native.Entry
open Bridge
set_option autoImplicit false
set_option maxHeartbeats 3000000

def blank (f : Schema.Func) : Schema.Func :=
  { f with locals := [], body := some [⟨.Return none,0,⟨0,0,0⟩⟩] }

def table (p : Schema.Program) (i : Nat) (f : Schema.Func) : Schema.Program :=
  { p with fns := p.fns.set i (blank f) }

def shape (p : Schema.Program) (i : Nat) (f : Schema.Func) : Bool :=
  decide (5 ≤ i) && unitEntry (blank f) && (body f).isNone &&
    f.locals.all (fun d => !d.ghost && !d.isMutable && (scalar d.ty).isSome) &&
    decide (f.locals.map sourceOrigin).Nodup && Auto.hasLoop (table p i f) == Auto.hasLoop p

variable {p : Schema.Program} {i : Nat} {f : Schema.Func}

theorem dispatch_eq (pos : p.fns[i]? = some f) (unit : body f = none)
    (m d : Nat) : Calls.dispatch (table p i f) m d = Calls.dispatch p m d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    funext j args
    rw [Calls.dispatch,Calls.dispatch,ih]
    change ((p.fns.set i (blank f))[j]?.bind _) = _
    by_cases eq : i = j
    · subst j
      have bound := List.getElem?_eq_some_iff.mp pos
      rw [List.getElem?_set_self bound.choose,pos]
      simp only [Option.bind_eq_bind,Option.bind_some,unit,show body (blank f) = none by rfl,Option.bind_none]
    · rw [List.getElem?_set_ne eq]
      rfl

theorem direct_eq (pos : p.fns[i]? = some f) (unit : body f = none)
    (m d : Nat) : Calls.direct (table p i f) m d = Calls.direct p m d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    funext j args
    rw [Calls.direct,Calls.direct,ih]
    change ((p.fns.set i (blank f))[j]?.bind _) = _
    by_cases eq : i = j
    · subst j
      have bound := List.getElem?_eq_some_iff.mp pos
      rw [List.getElem?_set_self bound.choose,pos]
      simp only [Option.bind_eq_bind,Option.bind_some,unit,show body (blank f) = none by rfl,Option.bind_none]
    · rw [List.getElem?_set_ne eq]
      rfl

theorem transfer (entry : p.entry = some i) (pos : p.fns[i]? = some f)
    (ok : shape p i f = true) (good : Auto.Correct (table p i f)) : Auto.Correct p := by
  simp only [shape,Bool.and_eq_true,Option.isNone_iff_eq_none,beq_iff_eq] at ok
  have unit := ok.1.1.1.2
  intro j g idx nonentry atFn
  have ne : i ≠ j := by rintro rfl; exact nonentry entry
  have atFn' : (table p i f).fns[j]? = some g := by
    simp only [table,List.getElem?_set_ne ne,atFn]
  obtain ⟨b,read,all⟩ := good j g idx nonentry atFn'
  refine ⟨b,read,?_⟩
  intro args adm
  obtain ⟨s,v,reply,only⟩ := all args adm
  refine ⟨s,v,reply,?_⟩
  intro t w
  simpa only [Auto.Runs,ok.2,Calls.Rec.Runs,dispatch_eq pos unit,direct_eq pos unit] using only t w

def Correct (p : Schema.Program) : Prop :=
  Auto.Correct p ∧ ∃ i f code, p.entry = some i ∧ p.fns[i]? = some f ∧
    shape p i f = true ∧ program f = some code ∧ Complete p f code (initial [])

theorem main (entry : p.entry = some i) (pos : p.fns[i]? = some f)
    (ok : shape p i f = true) {code : List Command} (seen : program f = some code)
    (safe : scan p f code [] = some ()) (good : Auto.Correct (table p i f)) : Correct p := by
  have all := transfer entry pos ok good
  refine ⟨all,i,f,code,entry,pos,ok,seen,complete all ?_ ?_ safe⟩
  · simp [Frame,initial]
  · simp [Live]

#print axioms dispatch_eq
#print axioms direct_eq
#print axioms transfer
#print axioms main
end Makoto.S1.CoreVC.Native.Entry
