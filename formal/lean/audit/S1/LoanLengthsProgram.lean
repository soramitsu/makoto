import LoanLengthsEdits

/-! An executable recognizer for store-only procedures. Check the actual
commands, including the index slot of each write and the exact place.
There is no invocation-state or semantic-coverage parameter. -/
namespace Makoto.S1.Loans.Nested.Borrow.Lengths
open Sequence Windows
set_option autoImplicit false
set_option maxHeartbeats 6000000

local instance : DecidableEq Proj := by
  intro a b
  cases a <;> cases b <;> first
    | exact isTrue rfl
    | exact decidable_of_iff _ (Proj.field.injEq _ _).to_iff.symm
    | exact decidable_of_iff _ (Proj.index.injEq _ _).to_iff.symm
    | exact decidable_of_iff _ (Proj.variant.injEq _ _).to_iff.symm
    | exact decidable_of_iff _ (Proj.range.injEq _ _ _ _).to_iff.symm
    | exact isFalse (by intro h; cases h)

local instance : DecidableEq Place := by
  intro a b
  cases a; cases b
  exact decidable_of_iff _ (Place.mk.injEq _ _ _ _).to_iff.symm

def parse : Local → Option (Place × Op)
  | .bounds i (.const (.scalar (.num .usize k))) p => do
    guard (k = k.toNat)
    return (p,.index i k.toNat)
  | .range p (.const (.scalar (.num .usize a))) (.const (.scalar (.num .usize b))) i j => do
    guard (a = a.toNat ∧ b = b.toNat)
    return (p,.window i j a.toNat b.toNat)
  | _ => none

theorem parsed {cmd : Local} {p : Place} {op : Op}
    (ok : parse cmd = some (p,op)) : cmd = op.cmd p := by
  unfold parse at ok
  split at ok <;> try contradiction
  · obtain ⟨_,yes,final⟩ := Option.bind_eq_some_iff.mp ok
    cases final
    simp only [guard] at yes
    split at yes <;> try contradiction
    rename_i equal
    simp only [Op.cmd,numberArg,natValue,Value.num,← equal]
  · obtain ⟨_,yes,final⟩ := Option.bind_eq_some_iff.mp ok
    cases final
    simp only [guard] at yes
    split at yes <;> try contradiction
    rename_i equal
    simp only [Op.cmd,numberArg,natValue,Value.num,← equal.1,← equal.2]

def write (p : Place) : Local → Option UInt8
  | .assign q (.const (.scalar (.num .u8 v))) => do
    let x := v.toNat.toUInt8
    guard (q = p ∧ v = x.toNat)
    return x
  | _ => none

theorem wrote {cmd : Local} {p : Place} {x : UInt8}
    (ok : write p cmd = some x) : cmd = .assign p (.const (octet x)) := by
  unfold write at ok
  split at ok <;> try contradiction
  obtain ⟨_,yes,final⟩ := Option.bind_eq_some_iff.mp ok
  cases final
  simp only [guard] at yes
  split at yes <;> try contradiction
  rename_i equal
  rw [equal.1,octet,Value.num,← equal.2]

abbrev Oracle := Nat → Nat → Option Ticket

def parseEdits (table : Nat → Option Ticket) : Regions.Core.Locals → Option (List Edit)
  | [] => some []
  | [( _,_)] => none
  | (n,first) :: (m,second) :: rest => do
    let (p,.index i k) ← parse first | none
    let v ← write (indexed p i) second
    let t ← table n
    return ⟨n,m,p,i,k,v,t⟩ :: (← parseEdits table rest)

theorem exactEdits {table : Nat → Option Ticket} {cmds : Regions.Core.Locals} {es : List Edit}
    (ok : parseEdits table cmds = some es) : cmds = instructions es := by
  induction cmds using parseEdits.induct generalizing es with
  | case1 => cases ok; rfl
  | case2 => contradiction
  | case3 n first m second rest ih =>
    rw [parseEdits] at ok
    obtain ⟨⟨p,op⟩,a,h⟩ := Option.bind_eq_some_iff.mp ok
    cases op <;> try contradiction
    obtain ⟨x,b,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨t,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ys,go,done⟩ := Option.bind_eq_some_iff.mp h
    cases done
    rw [parsed a,wrote b,ih go]
    rfl

def procedure (table : Nat → Option Ticket) (ts : Table) (f : Proc)
    (σ : Scope) : Block → Bool
  | .done commands => (parseEdits table commands).any (screen ts f σ (inputs f))
  | .call .. => false

def checkItem (p : Schema.Program) (g : Sequence.Graph) (tickets : Oracle) (i : Nat) :=
  match g.entries[i]?.join with
  | none => true
  | some (f,b) => (p.fns[i]?).any fun original => procedure (tickets i) g.types f (scope original) b

def verify (p : Schema.Program) (g : Sequence.Graph) (tickets : Oracle) :=
  (List.range g.entries.length).all (checkItem p g tickets)

variable {p : Schema.Program} {g : Sequence.Graph} {tickets : Oracle} {rank : Nat → Nat}
  {i : Nat} {f : Proc} {s : Frame}

theorem origin (ok : verify p g tickets = true) (seen : (g.env rank).lookup i = some f) :
    ∃ fn es, p.fns[i]? = some fn ∧ (g.env rank).code i = .done (instructions es) ∧
      parseEdits (tickets i) (instructions es) = some es ∧
      screen g.types f (scope fn) (inputs f) es = true := by
  change (g.entries[i]?.join).map Prod.fst = some f at seen
  obtain ⟨⟨proc,b⟩,entry,eq⟩ := Option.map_eq_some_iff.mp seen
  cases eq
  have small : i < g.entries.length := by
    by_cases bad : i < g.entries.length
    · exact bad
    rw [List.getElem?_eq_none (Nat.le_of_not_gt bad)] at entry
    contradiction
  have item := List.all_eq_true.mp ok i (List.mem_range.mpr small)
  rw [checkItem,entry] at item
  cases found : p.fns[i]? with
  | none => rw [found] at item; contradiction
  | some fn =>
    rw [found] at item
    cases b with
    | call => contradiction
    | done ops =>
      change (parseEdits (tickets i) ops).any _ = true at item
      cases read : parseEdits (tickets i) ops with
      | none => rw [read] at item; contradiction
      | some es =>
        rw [read] at item
        cases exactEdits read
        exact ⟨fn,es,rfl,by simp [Sequence.Graph.env,entry],read,item⟩

theorem run (ok : verify p g tickets = true) (seen : (g.env rank).lookup i = some f)
    (initial : Starts (g.env rank).toWorld f s) :
    ∃ es u, (g.env rank).code i = .done (instructions es) ∧
      scan g.types f.slots f.formals (instructions es) s = some u ∧
      Final (g.env rank) i f s u ∧ History i es s u := by
  obtain ⟨fn,es,_,body,_,certs⟩ := origin ok seen
  obtain ⟨u,checked,history⟩ := accepted certs initial.valid (startOccupied initial) i
  obtain ⟨ran,v,k⟩ := scanned initial.valid checked i
  exact ⟨es,u,body,checked,⟨v,k.returns,by rw [body]; exact .done ran⟩,history⟩

theorem total (ok : verify p g tickets = true) (rank : Nat → Nat) : Sequence.Entire (g.env rank) := by
  apply Sequence.entire
  intro i f seen s initial
  obtain ⟨_,_,body,checked,_⟩ := run ok seen initial
  rw [body,Sequence.conditions]
  exact Option.isSome_iff_exists.mpr ⟨_,checked⟩

theorem release {raw : CoreBytes.Bytes} (read : CoreBytes.Projected raw Schema.decode p)
    (body : Sequence.graph p = some g) (ok : verify p g tickets = true) :
    ∀ q, CoreBytes.Projected raw Schema.decode q →
      Sequence.graph q = some g ∧ verify q g tickets = true ∧ ∀ rank, Sequence.Entire (g.env rank) := by
  intro q same
  cases read.unique same
  exact ⟨body,ok,total ok⟩

end Makoto.S1.Loans.Nested.Borrow.Lengths
