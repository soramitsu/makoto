import EchoAtomicHistory

/-! Ordinary execution immediately following the atomic load.
    The bound on completions is a separate accounting premise.
    No fairness or wakeup assumption is needed for the decision. -/
namespace Makoto.S1.EchoCounter
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 4000000

def put (s : Store) (i : Nat) (v : V) : Store :=
  {s with locals := s.locals.set i v, tickets := s.tickets.filter (·.dst != i)}

def writable (s : Store) (i : Nat) := ∃ old, s.locals[i]? = some old ∧ old.owners = []

variable {s : Store} {x y : Int} {i : Nat} {v : V} {xs : List Site}

theorem installed (ok : writable s i) (live : v.live = true) :
    assign s ⟨i,[]⟩ v = some (put s i v) ∧ (put s i v).locals[i]? = some v ∧
      ∀ j, j ≠ i → (put s i v).locals[j]? = s.locals[j]? := by
  obtain ⟨old,slot,free⟩ := ok
  have lt := (List.getElem?_eq_some_iff.mp slot).choose
  refine ⟨?_,by simp [put,lt],fun j ne => by simp [put,Ne.symm ne]⟩
  rw [List.getElem?_eq_getElem lt] at slot
  cases slot
  simp [assign,locate,Raw.Full.resolve,Raw.Full.get,patch,live,free,guard,lt,Store.replace,put]

theorem copied (slot : s.locals[i]? = some v) (live : v.live = true) (free : v.owners = []) :
    readOperand s (.Copy i) = some (v,s) := by
  simp [readOperand,load,locate,slot,Raw.Full.resolve,Raw.Full.get,live,free,guard]

def compareKind : StmtKind := .Let 47 (.Binary .Ge (.Copy 46) (.Copy 22))

def decision (g : Func) (s : Store) (x : Int) : X Bool := do
  let u ← must (assign s ⟨46,[]⟩ (word x))
  let d ← Calls.inside g u compareKind
  let e ← branch d.data (.Copy 47)
  return e.advice.condition

theorem wordLive (x : Int) : (word x).live = true := by
  simp [word,number,Raw.Full.Value.live,Raw.Full.Value.every,filled]

theorem wordFree (x : Int) : (word x).owners = [] := by
  simp [word,number,Raw.Full.Value.owners,Raw.Full.Kind.owns]

theorem bitLive (b : Bool) : (bit b).live = true := by
  simp [bit,Raw.Full.Value.live,Raw.Full.Value.every,filled]

theorem bitFree (b : Bool) : (bit b).owners = [] := by
  simp [bit,Raw.Full.Value.owners,Raw.Full.Kind.owns]

theorem guardResult (g : Func) (x : Int) (accepted : s.locals[22]? = some (word y))
    (loadOk : writable s 46) (cmpOk : writable s 47) :
    decision g s x = .ok (decide (x ≥ y)) := by
  let u := put s 46 (word x)
  let b := decide (x ≥ y)
  obtain ⟨set,found,other⟩ := installed (v := word x) loadOk (wordLive x)
  have right : u.locals[22]? = some (word y) := (other 22 (by decide)).trans accepted
  have free : writable u 47 := by
    unfold writable
    rw [show u.locals[47]? = _ from other 47 (by decide)]
    exact cmpOk
  obtain ⟨saved,test,_⟩ := installed (v := bit b) free (bitLive b)
  have computed : compute u (.Binary .Ge (.Copy 46) (.Copy 22)) = .ok (bit b,u) := by
    have left : readOperand u (.Copy 46) = some (word x,u) := copied found (wordLive _) (wordFree _)
    have eval : binary .Ge (word x) (word y) = .ok (bit b) := rfl
    simp only [compute,left,must,bind,Except.bind,copied right (wordLive _) (wordFree _),eval]
    rfl
  have step : Calls.inside g u compareKind = .ok {data := put u 47 (bit b)} := by
    change perform g u (.Let 47 (.Binary .Ge (.Copy 46) (.Copy 22))) = _
    rw [perform,computed]
    change (do return {data := ← must (assign u ⟨47,[]⟩ (bit b))} : X Change) = _
    rw [saved]
    rfl
  have yes : branch (put u 47 (bit b)) (.Copy 47) =
      .ok {data := put u 47 (bit b), advice := {condition := b}} := by
    rw [branch,copied test (bitLive b) (bitFree b)]
    rfl
  have set' : assign s ⟨46,[]⟩ (word x) = some u := set
  simp only [decision,set',must,bind,Except.bind,step,yes]
  rfl

theorem allDone (g : Func) (accepted : s.locals[22]? = some (word y))
    (loadOk : writable s 46) (cmpOk : writable s 47)
    (range : Raw.Data.inRange .U64 y = true) (accounted : (count xs : Int) ≤ y) :
    decision g s (total xs) = .ok true ↔ (count xs : Int) = y := by
  rw [guardResult g _ accepted loadOk cmpOk]
  have limit : y < (2:Int)^64 := ((rangeEq _ _).mp range).2
  have fit : Fits false 64 (count xs : Int) :=
    ⟨Int.natCast_nonneg _,Int.lt_of_le_of_lt accounted limit⟩
  rw [total,wrapSame fit,Except.ok.injEq,decide_eq_true_eq]
  omega

#print axioms allDone
#print axioms guardResult
end Makoto.S1.EchoCounter
