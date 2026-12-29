import HostMixedReceiptReordered

/-! For definition-dependent proofs the meaning must satisfy the
    equations of the same decoded program. Keep model existence
    separate and retain the full earlier order and residual tests. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
open Ukehi

namespace Receipts

open NativeProof EvidenceReplay

structure Modeled where
  check : Schema.Program → Bytes → Ukehi.Claim → Bool
  sound : ∀ {p raw g}, check p raw g = true →
    ∀ m, Raw.Full.Goal.Follows p m → @Ukehi.Claim.valid m p g

namespace Modeled
variable (r : Modeled)

def add (s : Modeled) : Modeled where
  check p raw g := r.check p raw g || s.check p raw g
  sound := by
    intro p raw g yes
    rcases (Bool.or_eq_true _ _).mp yes with left | right
    · exact r.sound left
    exact s.sound right

def fromAdditional (a : Additional) : Modeled where
  check _ := a.check
  sound := fun {_ _ _} yes m _ => a.sound yes _ m

def run (p : Schema.Program) (raw : Bytes) (g : Ukehi.Claim) : Bool :=
  Order.run raw g || r.check p raw g

def accepts (p : Schema.Program) (rows : List Bytes) (ls : List Ukehi.Line) (i : Nat) : Bool :=
  Order.joined.accepts rows ls i ||
    match rows[i]?, ls[i]? with
    | some raw, some (_,g) => r.check p raw g
    | _,_ => false

variable {bs observer base : Bytes} {d : Document} {p : Schema.Program}
    {t : Packet} {ls : List Ukehi.Line} {rows : List Bytes} {profile : String}
    {cs : List EvidenceReplay.Cert} {i : Nat} {q : Observed}

theorem agrees {raw : Bytes} {k : Ukehi.Label} {g : Ukehi.Claim}
    (row : rows[i]? = some raw) (line : ls[i]? = some (k,g)) :
    r.run p raw g = r.accepts p rows ls i := by
  simp only [run,Order.agrees rows ls i row line,accepts,row,line]

theorem retained (old : Order.joined.accepts rows ls i = true) :
    r.accepts p rows ls i = true := by
  simp [accepts,old]

theorem extended (s : Modeled) (old : r.accepts p rows ls i = true) :
    (r.add s).accepts p rows ls i = true := by
  simp only [accepts,Bool.or_eq_true] at old
  rcases old with keep | pass
  · exact (r.add s).retained keep
  simp only [accepts,add,Bool.or_eq_true]
  right
  split at pass <;> try contradiction
  simp [pass]

theorem discharged (ok : audit bs observer = some (d,p,t,ls))
    (recorded : receive d profile base rows = some cs)
    (pos : d.goals[i]? = some q) (yes : r.accepts p rows ls i = true) :
    ∃ raw c digest g, rows[i]? = some raw ∧ cs[i]? = some c ∧
      EvidenceRead.read raw = some c ∧ EvidenceWire.canonical c = some raw ∧
      EvidenceRead.digest (.str q.digest) = some digest ∧
      c.toExpected = ⟨profile,base,q.key.id,digest⟩ ∧
      (published t)[i]? = some g ∧ ls[i]? = some (q.key,g) ∧
      lookup ls q.key.id = [(q.key,g)] ∧ render p (q.key,g) = some q.text ∧
      ∀ m, Raw.Full.Goal.Follows p m → @Ukehi.Claim.valid m p g := by
  rcases (Bool.or_eq_true _ _).mp yes with old | other
  · obtain ⟨raw,c,goal,g,atRaw,item,parsed,wire,ref,identity,pub,line,unique,text,valid⟩ :=
      Order.joined.discharged ok recorded pos old
    exact ⟨raw,c,goal,g,atRaw,item,parsed,wire,ref,identity,pub,line,unique,text,fun m _ => valid m⟩
  obtain ⟨raw,c,goal,g,atRaw,item,parsed,wire,ref,identity,pub,line,unique,text,_⟩ :=
    fromRelease ok recorded pos
  simp only [atRaw,line] at other
  exact ⟨raw,c,goal,g,atRaw,item,parsed,wire,ref,identity,pub,line,unique,text,r.sound other⟩

theorem inhabited (ok : audit bs observer = some (d,p,t,ls))
    (recorded : receive d profile base rows = some cs) (model : ∃ m, Raw.Full.Goal.Follows p m)
    (pos : d.goals[i]? = some q) (yes : r.accepts p rows ls i = true) :
    ∃ m g, Raw.Full.Goal.Follows p m ∧ (published t)[i]? = some g ∧
      lookup ls q.key.id = [(q.key,g)] ∧ @Ukehi.Claim.valid m p g := by
  obtain ⟨m,follows⟩ := model
  obtain ⟨_,_,_,g,_,_,_,_,_,_,pub,_,unique,_,valid⟩ := r.discharged ok recorded pos yes
  exact ⟨m,g,follows,pub,unique,valid m follows⟩

def Open [Meaning] (p : Schema.Program) (rows : List Bytes) (d : Document)
    (ls : List Ukehi.Line) : Prop :=
  ∀ (i : Nat) (q : Observed), d.goals[i]? = some q → r.accepts p rows ls i = false →
    ∃ g, lookup ls q.key.id = [(q.key,g)] ∧ g.valid p

theorem reduce [m : Meaning] (eqs : Raw.Full.Goal.Follows p m)
    (ok : audit bs observer = some (d,p,t,ls)) (recorded : receive d profile base rows = some cs) :
    Order.joined.Open p rows d ls ↔ r.Open p rows d ls := by
  constructor
  · intro original j seen atGoal pending
    exact original j seen atGoal (by
      cases eq : Order.joined.accepts rows ls j with
      | false => rfl
      | true => rw [r.retained eq] at pending; contradiction)
  intro rest j seen here _
  cases hit : r.accepts p rows ls j with
  | false => exact rest j seen here hit
  | true =>
    obtain ⟨_,_,_,g,_,_,_,_,_,_,_,_,lookup,_,valid⟩ := r.discharged ok recorded here hit
    exact ⟨g,lookup,valid m eqs⟩

theorem remaining [m : Meaning] (eqs : Raw.Full.Goal.Follows p m)
    (ok : audit bs observer = some (d,p,t,ls)) (recorded : receive d profile base rows = some cs) :
    Ordered p t ↔ r.Open p rows d ls ∧ ∀ g ∈ extra t, g.Valid p := by
  rw [Order.joined.remaining ok recorded,r.reduce eqs ok recorded]

theorem services [m : Meaning] (eqs : Raw.Full.Goal.Follows p m)
    (ok : audit bs observer = some (d,p,t,ls))
    (recorded : receive d profile base rows = some cs) (v : version d = .two) :
    Ordered p t ↔ r.Open p rows d ls := by
  rw [Order.joined.services ok recorded v,r.reduce eqs ok recorded]

end Modeled
end Receipts

#print axioms Receipts.Modeled.add
#print axioms Receipts.Modeled.fromAdditional
#print axioms Receipts.Modeled.agrees
#print axioms Receipts.Modeled.retained
#print axioms Receipts.Modeled.extended
#print axioms Receipts.Modeled.discharged
#print axioms Receipts.Modeled.inhabited
#print axioms Receipts.Modeled.reduce
#print axioms Receipts.Modeled.remaining
#print axioms Receipts.Modeled.services
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
