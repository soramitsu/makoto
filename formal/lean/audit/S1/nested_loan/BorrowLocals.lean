import BorrowStep

/-! Executable checks for the local instruction fragment of Regions.Core.
The checker uses slot reads and projection updates. It never calls execute,
run, resume, or a callee postcondition. -/
namespace Makoto.S1.Loans.Nested.Borrow
set_option maxHeartbeats 3000000

def fresh (ls : Slots) (loans : List Loan) (s : Frame) (i : Nat) (ty : Schema.Ty) (x : Value) :
    Option Frame := do
  guard ((s i).isNone && writable loans i && decide (localTy ls i = some ty))
  return setSlot s i (some x)

def number (s : Frame) (o : Operand) : Option Int := do
  let .scalar (.num .usize i) ← fetch s o | none
  guard (Ty.usize.Fits i)
  return i

def extent (s : Frame) (p : Place) : Option Nat := do
  let v ← readView s p
  return (← v.value.elems).length

def advance (types : Table) (ls : Slots) (loans : List Loan) (s : Frame) :
    Local → Option Frame
  | .bind dst (.load p) => do
    let a ← project types ls p
    let v ← readView s p .copy
    fresh ls loans s dst a v.value
  | .assign p o => put types ls loans s p o
  | .bounds dst o p => do
    let i ← number s o
    let n ← extent s p
    guard (¬(i < 0 ∨ i ≥ (n : Int)))
    fresh ls loans s dst (.Int .Usize) (.num .usize i)
  | .range p lo hi l h => do
    let i ← number s lo
    let j ← number s hi
    let n ← extent s p
    guard (l ≠ h ∧ ¬(i < 0 ∨ j < i ∨ j > (n : Int)))
    let t ← fresh ls loans s l (.Int .Usize) (.num .usize i)
    fresh ls loans t h (.Int .Usize) (.num .usize j)
  | _ => none

def scan (types : Table) (ls : Slots) (loans : List Loan) :
    Regions.Core.Locals → Frame → Option Frame
  | [],s => some s
  | (_,cmd)::rest,s => (advance types ls loans s cmd).bind (scan types ls loans rest)

variable {types : Table} {ls : Slots} {loans : List Loan}
  {s t : Frame} {p : Place} {dst : Nat} {i : Int} {a : Schema.Ty} {x : Value}
  {o : Operand} {cmd : Local} {code : Regions.Core.Locals}

theorem freshened (valid : Valid types ls s) (typed : Typed types a x)
    (ok : fresh ls loans s dst a x = some t) :
    t = setSlot s dst (some x) ∧ Valid types ls t ∧ Keeps loans s t := by
  obtain ⟨_,guarded,eq⟩ := Option.bind_eq_some_iff.mp ok
  cases eq
  simp only [guard] at guarded
  split at guarded <;> try contradiction
  rename_i good
  simp only [Bool.and_eq_true,Option.isNone_iff_eq_none,decide_eq_true_eq] at good
  exact ⟨rfl,update valid good.2 typed good.1.2 (fun _ h => by rw [good.1.1] at h; contradiction)⟩

theorem numbered (ok : number s o = some i) :
    operand s o = some (.num .usize i,s) ∧ Typed types (.Int .Usize) (.num .usize i) := by
  obtain ⟨v,seen,h⟩ := Option.bind_eq_some_iff.mp ok
  cases v <;> try contradiction
  rename_i scalar
  cases scalar <;> try contradiction
  rename_i ty n
  cases ty <;> try contradiction
  obtain ⟨_,guarded,eq⟩ := Option.bind_eq_some_iff.mp h
  cases eq
  simp only [guard] at guarded
  split at guarded <;> try contradiction
  exact ⟨fetched seen,.int ‹Ty.usize.Fits _›⟩

theorem measured {n : Nat} (ok : extent s p = some n) :
    ∃ v xs, readView s p = some v ∧ v.value.elems = some xs ∧ n = List.length xs := by
  obtain ⟨_,viewed,h⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,elems,eq⟩ := Option.bind_eq_some_iff.mp h
  cases eq
  exact ⟨_,_,viewed,elems,rfl⟩

theorem step (valid : Valid types ls s) (ok : advance types ls loans s cmd = some t)
    (loc : Makoto.S1.Site) :
    execute loc s cmd = .ok t ∧ Valid types ls t ∧ Keeps loans s t := by
  cases cmd with
  | bind dst rv =>
    cases rv <;> try contradiction
    obtain ⟨_,ty,h⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,viewed,done⟩ := Option.bind_eq_some_iff.mp h
    have typed := viewTyped valid ty (readView_allowed viewed).1
    obtain ⟨rfl,post⟩ := freshened valid typed done
    refine ⟨?_,post⟩
    simp [execute,eval,need,viewed,Bind.bind,Except.bind]
    rfl
  | assign =>
    obtain ⟨⟨_,read,written⟩,post⟩ := placed valid ok
    refine ⟨?_,post⟩
    simp [execute,read,written,need,Bind.bind,Except.bind]
  | bounds =>
    obtain ⟨_,num,h⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,len,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,guarded,done⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨source,typed⟩ := numbered (types := types) num
    obtain ⟨_,_,viewed,elems,rfl⟩ := measured len
    obtain ⟨rfl,post⟩ := freshened valid typed done
    simp only [guard] at guarded
    split at guarded <;> try contradiction
    rename_i safe
    refine ⟨?_,post⟩
    simp only [execute,source,Value.num,need,viewed,elems,Bind.bind,Except.bind,if_neg safe]
    rfl
  | range =>
    obtain ⟨_,left,h⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,right,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,len,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,guarded,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,first,second⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨lo,lt⟩ := numbered (types := types) left
    obtain ⟨hi,ht⟩ := numbered (types := types) right
    obtain ⟨_,_,viewed,elems,rfl⟩ := measured len
    obtain ⟨rfl,typed,kept⟩ := freshened valid lt first
    obtain ⟨rfl,post,secondKeep⟩ := freshened typed ht second
    simp only [guard] at guarded
    split at guarded <;> try contradiction
    rename_i safe
    refine ⟨?_,post,kept.trans secondKeep⟩
    simp only [execute,lo,hi,Value.num,need,viewed,elems,Bind.bind,Except.bind,
      beq_iff_eq,if_neg safe.1,if_neg safe.2]
    rfl
  | variant | drop => contradiction

theorem scanned (valid : Valid types ls s) (ok : scan types ls loans code s = some t)
    (id : Nat) :
    Regions.Core.run id code s = some t ∧ Valid types ls t ∧ Keeps loans s t := by
  induction code generalizing s with
  | nil => cases ok; exact ⟨rfl,valid,.refl⟩
  | cons op cmds ih =>
    obtain ⟨n,cmd⟩ := op
    obtain ⟨_,one,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨ran,typed,kept⟩ := step valid one ⟨id,n⟩
    obtain ⟨done,post,final⟩ := ih typed rest
    rw [Regions.Core.run,ran]
    exact ⟨done,post,kept.trans final⟩

end Makoto.S1.Loans.Nested.Borrow
