import LoanLengthsProgram
import AggregateReplay

/-! Extend the no-call store checker to full direct arithmetic.
    The original ticket is checked against the independently parsed
    place, temporary, index, source version and field layout. The proof
    follows the store induction from LoanLengthsEdits and uses the same
    operational rules, type preservation and readback theorem. -/
namespace Makoto.S1.Aggregate
open Loans Loans.Nested Loans.Nested.Borrow

abbrev At := Nat → Option (Obligation × Lengths.Ticket)
abbrev EvidenceTable := Nat → At

def files (table : At) : Nat → Option Lengths.Ticket := fun j => (table j).map Prod.snd

namespace Chains
open Sequence Lengths
set_option autoImplicit false
set_option maxHeartbeats 6000000

abbrev Matching (ts : Table) (f : Proc) (σ : Lengths.Scope) (e : Edit) (a : Obligation) :=
  layout ts f.slots e.place = some a.layout ∧ σ.binder e.place.root = some a.binder ∧
  e.op.label σ e.site = a.label ∧ a.limit = e.op.limit

def admit (table : At) (ts : Table) (f : Proc) (σ : Lengths.Scope) (e : Edit) : Option Unit := do
  let pair ← table e.site
  guard (Matching ts f σ e pair.1)
  checkTicket pair.1 e.ticket

def pass (table : At) (ts : Table) (f : Proc) (σ : Lengths.Scope) (live : Domain) (e : Edit) :=
  e.shape ts f live && (admit table ts f σ e).isSome

def screen (table : At) (ts : Table) (f : Proc) : Lengths.Scope → Domain → List Edit → Bool
  | _,_,[] => true
  | σ,live,e::rest => pass table ts f σ live e &&
    screen table ts f (σ.bump e.place.root) (extend live e) rest

variable {ts : Table} {f : Proc} {σ : Lengths.Scope} {s : Frame} {e : Edit}
  {es : List Edit} {live : Domain} {table : At}

theorem facts (ok : admit table ts f σ e = some ()) :
    ∃ a pair, table e.site = some (a,pair) ∧ Matching ts f σ e a ∧ checkTicket a e.ticket = some () := by
  obtain ⟨⟨a,t⟩,seen,next⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,ok,checked⟩ := Option.bind_eq_some_iff.mp next
  simp only [guard] at ok
  split at ok <;> try contradiction
  exact ⟨a,t,seen,by assumption,checked⟩

theorem performed (ok : pass table ts f σ live e = true)
    (valid : Valid ts f.slots s) (domain : occupied s = live) (id : Nat) :
    ∃ u, advance ts f.slots f.formals s e.check = some (e.op.stage s) ∧
      advance ts f.slots f.formals (e.op.stage s) e.store = some u ∧
      Valid ts f.slots u ∧ occupied u = extend live e ∧ Done id e s u := by
  subst live
  simp only [pass,Edit.shape,Bool.and_eq_true,decide_eq_true_eq,
    Option.isSome_iff_exists] at ok
  obtain ⟨⟨⟨⟨source,space⟩,free⟩,typed⟩,⟨⟨⟩,receipt⟩⟩ := ok
  obtain ⟨a,_,_,matched,granted⟩ := facts receipt
  obtain ⟨shape,_,_,limitEq⟩ := matched
  have ready := (selected granted).fits
  rw [limitEq] at ready
  have first := advanced (ts := ts) (f := f) (op := e.op) (size shape valid source) ready space
  obtain ⟨step1,after,_⟩ := step valid first ⟨id,e.site⟩
  have bound : e.position < a.layout.width := ready
  have access : occupied (e.op.stage s) = extend (occupied s) e := by
    funext j
    simp only [occupied,Edit.op,Op.stage,setSlot,extend]
    split <;> rfl
  simp [Edit.op,Op.space,vacant,occupied] at space
  have different : e.slot ≠ e.place.root := by
    intro shared
    have empty : s e.place.root = none := shared ▸ space.1.1.1
    simp [occupied,empty] at source
  have number : S1.index (e.op.stage s) e.slot = some e.position := by
    simp [S1.index,Edit.op,Op.stage,natValue,Value.num,setSlot,space.2,guard]
  have still : occupied (e.op.stage s) e.place.root = true := by
    rw [access,extend,if_neg (Ne.symm different)]
    exact source
  obtain ⟨t,second,preserved,outside,readback⟩ :=
    Lengths.store after shape still number bound different typed free e.value
  have run : advance ts f.slots f.formals (e.op.stage s) e.store = some t := second
  obtain ⟨step2,final,_⟩ := step after run ⟨id,e.write⟩
  refine ⟨t,first,run,final,preserved.trans access,step1,step2,readback,?_,?_⟩
  · unfold S1.index
    rw [outside e.slot different]
    exact number
  · intro j disjoint other
    exact (outside j disjoint).trans (slot_frame _ _ other)

theorem accepted (ok : Chains.screen table ts f σ live es = true) (valid : Valid ts f.slots s)
    (domain : occupied s = live) (id : Nat) :
    ∃ t, scan ts f.slots f.formals (instructions es) s = some t ∧ History id es s t := by
  induction es generalizing σ live s with
  | nil => exact ⟨s,rfl,.nil⟩
  | cons e rest ih =>
    obtain ⟨first,more⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨t,seen,written,typed,post,done⟩ := Chains.performed first valid domain id
    obtain ⟨u,complete,history⟩ := ih more typed post
    refine ⟨_,?_,.cons done history⟩
    simp only [instructions,scan,seen,written,Option.bind,complete]

def procedure (table : At) (ts : Table) (f : Proc)
    (σ : Lengths.Scope) : Block → Bool
  | .done commands => (parseEdits (files table) commands).any (Chains.screen table ts f σ (inputs f))
  | .call .. => false

def checkItem (p : Schema.Program) (g : Sequence.Graph) (tickets : EvidenceTable) (i : Nat) :=
  match g.entries[i]?.join with
  | none => true
  | some (f,b) => (p.fns[i]?).any fun original => Chains.procedure (tickets i) g.types f (scope original) b

def verify (p : Schema.Program) (g : Sequence.Graph) (tickets : EvidenceTable) :=
  (List.range g.entries.length).all (Chains.checkItem p g tickets)

variable {p : Schema.Program} {g : Sequence.Graph} {tickets : EvidenceTable} {rank : Nat → Nat}
  {i : Nat} {f : Proc} {s : Frame}

theorem origin (ok : Chains.verify p g tickets = true) (seen : (g.env rank).lookup i = some f) :
    ∃ fn es, p.fns[i]? = some fn ∧ (g.env rank).code i = .done (instructions es) ∧
      parseEdits (files (tickets i)) (instructions es) = some es ∧
      Chains.screen (tickets i) g.types f (scope fn) (inputs f) es = true := by
  change (g.entries[i]?.join).map Prod.fst = some f at seen
  obtain ⟨⟨proc,b⟩,entry,eq⟩ := Option.map_eq_some_iff.mp seen
  cases eq
  have small : i < g.entries.length := by
    by_cases bad : i < g.entries.length
    · exact bad
    rw [List.getElem?_eq_none (Nat.le_of_not_gt bad)] at entry
    contradiction
  have item := List.all_eq_true.mp ok i (List.mem_range.mpr small)
  rw [Chains.checkItem,entry] at item
  cases found : p.fns[i]? with
  | none => rw [found] at item; contradiction
  | some fn =>
    rw [found] at item
    cases b with
    | call => contradiction
    | done ops =>
      change (parseEdits (files (tickets i)) ops).any _ = true at item
      cases read : parseEdits (files (tickets i)) ops with
      | none => rw [read] at item; contradiction
      | some es =>
        rw [read] at item
        cases exactEdits read
        exact ⟨fn,es,rfl,by simp [Sequence.Graph.env,entry],read,item⟩

theorem run (ok : Chains.verify p g tickets = true) (seen : (g.env rank).lookup i = some f)
    (initial : Starts (g.env rank).toWorld f s) :
    ∃ es u, (g.env rank).code i = .done (instructions es) ∧
      scan g.types f.slots f.formals (instructions es) s = some u ∧
      Final (g.env rank) i f s u ∧ History i es s u := by
  obtain ⟨fn,es,_,body,_,certs⟩ := Chains.origin ok seen
  obtain ⟨u,checked,history⟩ := Chains.accepted certs initial.valid (startOccupied initial) i
  obtain ⟨ran,v,k⟩ := scanned initial.valid checked i
  exact ⟨es,u,body,checked,⟨v,k.returns,by rw [body]; exact .done ran⟩,history⟩

theorem total (ok : Chains.verify p g tickets = true) (rank : Nat → Nat) : Sequence.Entire (g.env rank) := by
  apply Sequence.entire
  intro i f seen s initial
  obtain ⟨_,_,body,checked,_⟩ := Chains.run ok seen initial
  rw [body,Sequence.conditions]
  exact Option.isSome_iff_exists.mpr ⟨_,checked⟩

#print axioms performed
#print axioms total
end Chains
end Makoto.S1.Aggregate
