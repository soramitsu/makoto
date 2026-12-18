import FlowDecode
import FlowWP
import FlowSound
import FlowComplete

namespace Makoto.S1.Bridge
open Windows

variable {c : Config} {ds : Table} {inv : Inventory} {bytes : CoreBytes.Bytes}

-- Compare terms, indices, order and exact printed statements. In
-- particular a list of true goals alone cannot satisfy this relation.
structure Matches (ds : Table) (inv : Inventory) : Prop where
  raw : generate ds = some inv.goals
  printed : inv.wellFormed = true

theorem Inventory.unique {other : Inventory} (left : inv.wellFormed = true)
    (right : other.wellFormed = true) (eq : inv.goals = other.goals) :
    inv = other := by
  simp only [Inventory.wellFormed,Inventory.scoped,Bool.and_eq_true,beq_iff_eq] at left right
  cases inv
  cases other
  simp only [Inventory.mk.injEq]
  exact ⟨left.1.1.1.trans right.1.1.1.symm,eq,
    left.2.trans ((congrArg (List.map Goal.lines) eq).trans right.2.symm)⟩

theorem Matches.unique {other : Inventory} (a : Matches ds inv) (b : Matches ds other) :
    inv = other :=
  Inventory.unique a.printed b.printed (Option.some.inj (a.raw.symm.trans b.raw))

theorem generated_iff (safe : c.safe) (same : Matches (table c) inv) :
    Valid inv.goals ↔ Forward.AllGoals (program (table c)) := by
  have eq := Option.some.inj ((shape c).symm.trans same.raw)
  rw [← eq,← obligations_iff safe]
  exact ⟨sufficient safe,complete⟩

structure Checked (bytes : CoreBytes.Bytes) (inv : Inventory) (c : Config) : Prop where
  source : CoreBytes.Projected bytes decodeFlow (table c)
  matchesGoals : Matches (table c) inv
  bounded : c.safe
  valid : Valid inv.goals

theorem from_bytes {j : NativeProof.CoreJson.J} {depth : Nat}
    (encoded : CoreBytes.encode depth j = some bytes) (decoded : decodeFlow j = some (table c))
    (safe : c.safe) (eq : emitted c = inv.goals) (printed : inv.wellFormed = true)
    (valid : Valid inv.goals) : Checked bytes inv c :=
  ⟨⟨depth,j,encoded,decoded⟩,⟨(shape c).trans (congrArg some eq),printed⟩,safe,valid⟩

theorem Checked.exact (ok : Checked bytes inv c) :
    ∃ p, CoreBytes.Projected bytes Schema.decode p ∧
      ∀ q, CoreBytes.Projected bytes Schema.decode q →
        ∃ t, interpret q = some t ∧ t.length = q.fns.length ∧ Matches t inv ∧
          Forward.AllGoals (program t) ∧ Correct (program t) := by
  obtain ⟨p,read,lowered,count⟩ := projected ok.source
  refine ⟨p,read,?_⟩
  intro q same
  cases read.unique same
  have h := (generated_iff ok.bounded ok.matchesGoals).mp ok.valid
  exact ⟨_,lowered,count.symm,ok.matchesGoals,h,Forward.sound h⟩

theorem Checked.returns (ok : Checked bytes inv c) (decoded : CoreBytes.Projected bytes decodeFlow ds)
    (x : Int) (wx : wf x) (le : x ≤ c.maxSeed) :
    let p := program ds
    Terminates p (p.lookup 6).body (initial [x]) ∧
    (∃ t g, Run p (p.lookup 6).body (initial [x]) t (.ret c.expected) g ∧ g) ∧
    ∀ v, (∃ t g, Run p (p.lookup 6).body (initial [x]) t (.ret v) g) ↔ v = (c.expected : Int) := by
  cases ok.source.unique decoded
  have required := obligations_of_wp ((Forward.exact _).mp
    ((generated_iff ok.bounded ok.matchesGoals).mp ok.valid))
  have total := drain_total ok.bounded required x wx le
  exact ⟨total.1,total.2,fun v => drain_iff ok.bounded required x v wx le⟩

end Makoto.S1.Bridge
