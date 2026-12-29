import DataErasedCurrencyFinish
import DataCallPlaces

/-! Close the three reachable bodies under one specification model.
    The byte-level conclusion executes the original program. Checks
    on the projected table justify enough call depth and steps. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Currency
open Schema Interleaved
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 7300000
attribute [local instance] money

def keep (i : Nat) := [10,15,16].contains i
def level (i : Nat) := if i == 10 then 1 else 0
def project (p : Program) := Table.table (Table.retain p keep)
def rule := Calls.sureWith true
def supported (i : Nat) := decide (i < 9)

def checks (rows : Table.Rows) : Bool :=
  rows.all fun item => item.2.all fun g => dependsOn supported g && proves g

def verify (bs : List UInt8) (fuel : Nat) : Option (Program × Table.Rows) := do
  let p ← Erased.read bs
  _root_.guard (definitions p)
  let rows ← Table.inspect rule (Table.retain p keep) level fuel
  _root_.guard (checks rows)
  return (p,rows)

variable {p : Program} {i fuel : Nat} {rows : Table.Rows} {bs : List UInt8}
    {f : Func} {code : Block} {args : List Value}

structure Checked (bs : List UInt8) (fuel : Nat) (p : Program) (rows : Table.Rows) : Prop where
  read : decodeAll bs = some p
  unique : ∀ q, Raw.Represents bs q ↔ q = p
  equations : ∀ i ∈ [0,1,2,3,4,5,6,7,8], Equation p i
  generated : Table.inspect rule (Table.retain p keep) level fuel = some rows
  covered : ∀ item ∈ rows, ∀ g ∈ item.2, dependsOn supported g = true
  all : Table.All (project p) rows

theorem verified (ok : verify bs fuel = some (p,rows)) : Checked bs fuel p rows := by
  simp only [verify,exactRead,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨_,read,_,defs,_,generated,_,all,rfl,rfl⟩ := ok
  refine ⟨read,Raw.uniqueAt read,equations defs,generated,?_,?_⟩
  · intro item mem g inside
    exact (Bool.and_eq_true_iff.mp
      (List.all_eq_true.mp (List.all_eq_true.mp all item mem) g inside)).1
  · intro item mem g inside
    exact sound (Bool.and_eq_true_iff.mp
      (List.all_eq_true.mp (List.all_eq_true.mp all item mem) g inside)).2

theorem projected {d z : Calls.Result} {out : Calls.Good}
    (link : Transcript d z) (ok : d = .success out) :
    ∃ v, z = .success v ∧ out.memory = v.memory := by
  cases link <;> cases ok
  exact ⟨_,rfl,rfl⟩

theorem restores {b : Budget} {n : Nat} {out : Calls.Good}
    (seen : Checked bs fuel p rows) (selected : keep i = true)
    (slot : p.fns[i]? = some f)
    (run : Calls.enter (Table.retain p keep) i args b n = .success out) :
    Calls.Lengths (project p) (Table.layout f) args out := by
  obtain ⟨v,done,mem⟩ := projected (Table.entry _ _ _ _ _ _) run
  obtain ⟨g,_,_,_,start,_⟩ := Calls.ensured done
  have index := Table.tableIndex (Table.selected slot selected)
  have same := start.2.1
  rw [index] at same
  cases same
  have len := Calls.lengths (Calls.sureWithLend true)
    (Table.accepted seen.generated) start Calls.noDuty done
  unfold Calls.Lengths
  rw [mem]
  exact len

theorem member (ok : verify bs fuel = some (p,rows)) (selected : keep i = true)
    (slot : p.fns[i]? = some f) (decl : f.body = some code) (finite : f.mayDiverge = false)
    (good : Static.Admissible p f args) (pre : Requires (project p) (Table.layout f) args) :
    ∃ depth steps, ∀ b : Budget, depth ≤ b.depth → steps ≤ b.steps → ∀ n,
      rank b (first i code) < n →
        ∃ out, Calls.entryAt (bs.length+1) bs i args b n = .success out ∧
          Promises (project p) (Table.layout f) args out.memory.live.store out.value ∧
          Calls.Ensures p i args b n out ∧
          Calls.Lengths (project p) (Table.layout f) args out := by
  have seen := verified ok
  obtain ⟨d,t,ready⟩ := Table.totalTable (Calls.sureWithLend true) seen.generated seen.all
    (Table.selected slot selected) decl finite (Table.admissible good) pre Calls.noInput
  have read : decodeAt (bs.length+1) bs = some p := seen.read
  refine ⟨d,t,fun b depth steps n rank' => ?_⟩
  obtain ⟨out,run,post⟩ := ready b depth steps n rank'
  have done := Calls.Extend.enter (Table.retained p keep) run
  exact ⟨out,by rw [Calls.entryRead read]; exact done,post,Calls.ensured done,restores seen selected slot run⟩

#print axioms verified
#print axioms restores
#print axioms member
end Makoto.S1.Raw.Full.Goal.Erased.Currency
