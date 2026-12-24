import InnerLengthRows
import OrderedSites

/-! A selected decoder ordinal is a coordinate of the ordered execution
site table. Use the same opcode and outer condition for the selector
and operand machine. The single case starts after the earlier guards. -/
namespace NiuePay.InnerJoin
open OperandMachine
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
noncomputable section

inductive Family where
  | single (offset : Fin 11235) (gated : Bool)
  | multiple (certificate : InnerLengths.Certified)

structure Decoder where
  name : String
  target : String
  family : Family

structure Lengths where
  sme : Bool
  sm : Bool
  svl : Int
  nsvl : Int

def Decoder.offset (d : Decoder) : Nat :=
  match d.family with
  | .single first _ => first.val
  | .multiple item => item.row.offset

def Decoder.count (d : Decoder) : Nat :=
  match d.family with
  | .single _ _ => 1
  | .multiple item => item.row.count

def Decoder.gated (d : Decoder) : Bool :=
  match d.family with
  | .single _ flag => flag
  | .multiple item =>
    match item.row.mode with
    | .size t _ => t.gated
    | _ => false

def inputs (r : Registers) (l : Lengths) : InnerLengths.State :=
  ⟨r.word.toNat, EntryCondition.holds r.flags, l.sme, l.sm, l.svl, l.nsvl⟩

def select (d : Decoder) (r : Registers) (l : Lengths) (c : Bool) :
    List InnerLengths.Ask × InnerLengths.Exit :=
  match d.family with
  | .single _ flag =>
    if !flag || EntryCondition.holds r.flags then ([],.call 0) else ([],.quiet)
  | .multiple item => InnerLengths.select (inputs r l) c item.row

theorem bound (d : Decoder) : d.offset + d.count ≤ 11235 := by
  cases h : d.family with
  | single f _ => simp only [Decoder.offset,Decoder.count,h]; omega
  | multiple item => simpa [Decoder.offset,Decoder.count,h] using item.bound

def position (d : Decoder) (i : Fin d.count) : Fin OrderedSites.rows.length :=
  ⟨d.offset+i.val, by rw [OrderedSites.count]; have := bound d; omega⟩

def ticket (d : Decoder) (i : Fin d.count) : {q // q ∈ OrderedSites.rows} :=
  ⟨OrderedSites.rows.get (position d i),List.get_mem _ _⟩

def lookup (d : Decoder) (i : Fin d.count) : OperandSites.Site :=
  OrderedSites.site (ticket d i)

theorem selectors (d : Decoder) (r : Registers) (l : Lengths) :
    select d r l true = select d r l false := by
  cases h : d.family with
  | single => simp [select,h]
  | multiple item => simpa [select,h] using InnerLengths.selectors (inputs r l) _ item.ok

theorem in_range (d : Decoder) (r : Registers) (l : Lengths) (i : Nat)
    (hit : (select d r l false).2 = .call i) : i < d.count := by
  cases h : d.family with
  | single f flag =>
    simp only [select,h] at hit
    split at hit <;> simp_all [Decoder.count]
  | multiple item =>
    simp only [select,h] at hit
    simp only [Decoder.count,h]
    exact (InnerLengths.terminal item (inputs r l) (fun _ => false)).2.2.2 i hit |>.1

theorem opened (d : Decoder) (r : Registers) (l : Lengths) (i : Nat)
    (hit : (select d r l false).2 = .call i) :
    (!d.gated || EntryCondition.holds r.flags) = true := by
  cases h : d.family with
  | single f flag =>
    simp only [select,h] at hit
    split at hit <;> simp_all [Decoder.gated]
  | multiple item =>
    cases m : item.row.mode with
    | size t vl =>
      cases v : t.gated with
      | false => simp [Decoder.gated,h,m,v]
      | true =>
        cases g : EntryCondition.holds r.flags with
        | true => simp [Decoder.gated,h,m]
        | false => simp [select,h,InnerLengths.select,m,inputs,v,g] at hit
    | _ => simp [Decoder.gated,h,m]

def Aligned (d : Decoder) := ∀ i : Fin d.count, (lookup d i).gated = d.gated

theorem local_site (d : Decoder) (i : Fin d.count) (r : Registers)
    (ok : OperandSites.atCall (lookup d i) r) :
    ∃ result, ∀ c, OperandSites.evaluate (lookup d i) r ok c = some result :=
  OrderedSites.every (ticket d i) r ok

theorem selected (d : Decoder) (r : Registers) (l : Lengths) (i : Fin d.count)
    (aligned : Aligned d) (hit : (select d r l false).2 = .call i.val)
    (ok : OperandSites.atCall (lookup d i) r) :
    (select d r l true).2 = .call i.val ∧
      ∃ vs, vs.length = (lookup d i).program.2.length ∧ ∀ c,
        OperandSites.evaluate (lookup d i) r ok c = some (.invoke vs) := by
  have accepted : OperandSites.passed (lookup d i) r = true := by
    rw [OperandSites.passed,aligned]
    exact opened d r l i.val hit
  exact ⟨by rwa [selectors],(OperandSites.reached _ r ok accepted).1⟩

#print axioms bound
#print axioms selectors
#print axioms in_range
#print axioms opened
#print axioms local_site
#print axioms selected
end
end NiuePay.InnerJoin
