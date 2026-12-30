import HostMixedReceiptClassified
import HostMixedReceiptBatches

/-! Reconstruct the auxiliary constraints for one or two byte sequences
    at zero, the current size and the maximum unsigned word. The
    auxiliary columns never occur in the original question. Prove
    simultaneous satisfiability without assumptions on the host data. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

open Ukehi

namespace Receipts.Reads
open NativeProof EvidenceReplay

def fresh (g : Obligation) : Nat := g.binders.foldl (fun i v => max i (v.id+1)) 0

def aux (i : Nat) : Term := .var (.free i .MathInt)

def upper : Term := .int 18446744073709551615

def guardAt (a : Term) (i : Term) : Term := .bin .lt i (.len a)

def values (a b : Term) (i : Term) (start : Nat) : List Term :=
  [.bin .imp (guardAt a i) ((aux start).range .U8),
   .bin .imp (guardAt b i) ((aux (start+1)).range .U8)]

def defaultAt (k : Term) (j : Nat) : Term := .bin .or k (.bin .eq (aux j) (.int 0))

def copyAt (k : Term) (i j : Nat) : Term := .bin .imp k (.bin .eq (aux i) (aux j))

def extra (a b x : Term) (cap : Int) (n : Nat) : List Term :=
  let zero := Term.int 0
  let nonneg := Term.bin .le zero x
  let byte := (Term.int 0).range .U8
  let implies := Term.bin .imp nonneg
  let always := Term.bin .imp (.prop true)
  [always (always byte)] ++ (values a b zero n).map always ++
  [implies (.bin .imp (.bin .lt x (.int cap)) byte)] ++
  (values a b x (n+2)).map implies ++ [.prop true] ++
  (values a b upper (n+4)).map always ++
  [always byte] ++ values a b zero n ++ values a b upper (n+4) ++
  [defaultAt (guardAt a zero) n,
   defaultAt (guardAt b zero) (n+1),
   copyAt (.bin .eq x zero) (n+2) n,
   defaultAt (.bin .and nonneg (guardAt a x)) (n+2),
   copyAt (.bin .eq x zero) (n+3) (n+1),
   defaultAt (.bin .and nonneg (guardAt b x)) (n+3),
   copyAt (.bin .eq upper x) (n+4) (n+2),
   defaultAt (guardAt a upper) (n+4),
   copyAt (.bin .eq upper x) (n+5) (n+3),
   defaultAt (guardAt b upper) (n+5)]



def extraOne (a x : Term) (n : Nat) : List Term :=
  let zero := Term.int 0
  let nonneg := Term.bin .le zero x
  let bound := fun (i : Term) (j : Nat) =>
    Term.bin .imp (guardAt a i) ((aux j).range .U8)
  [.bin .imp (.prop true) (bound zero n),
   .bin .imp nonneg (bound x (n+1)),
   .bin .imp (.prop true) (bound upper (n+2)),
   defaultAt (guardAt a zero) n,
   copyAt (.bin .eq x zero) (n+1) n,
   defaultAt (.bin .and nonneg (guardAt a x)) (n+1),
   copyAt (.bin .eq upper x) (n+2) (n+1),
   defaultAt (guardAt a upper) (n+2)]

/-- Preserve the complete original valuation. The added read results
    occur only in new premises. Zero is a simultaneous witness to
    their range, equality and out-of-range constraints. -/
def extendEnv (n : Nat) (ρ : Valuation) : Valuation
  | .free i ty => if i < n then ρ (.free i ty) else .int 0
  | .bound j => ρ (.bound j)

variable [Meaning] {p : Schema.Program} {a b x : Term} {n : Nat} {ρ : Valuation}

omit [Meaning] in
theorem agrees : Agree n ρ (extendEnv n ρ) :=
  ⟨fun i t lt => by simp [extendEnv,lt],fun _ => rfl⟩

theorem auxiliary {k : Nat} (le : n ≤ k) :
    (aux k).val p (extendEnv n ρ) = .int 0 := by
  simp [aux,extendEnv,Nat.not_lt.mpr le]

theorem byteOK {t : Term} (z : t.val p (extendEnv n ρ) = .int 0) :
    (t.range .U8).holds p (extendEnv n ρ) := by
  simp only [Term.range,Term.and,Term.le,Term.holdsAnd,Term.holdsLe,z,Term.valInt,Image.numInt]
  decide

theorem extensions {cap : Int} : ∀ t ∈ extra a b x cap n, t.holds p (extendEnv n ρ) := by
  have zero : ∀ j, (aux (n+j)).val p (extendEnv n ρ) = .int 0 :=
    fun j => auxiliary (Nat.le_add_right _ _)
  have first : (aux n).val p (extendEnv n ρ) = .int 0 := zero 0
  have byte : ∀ j, ((aux (n+j)).range .U8).holds p (extendEnv n ρ) :=
    fun j => byteOK (zero j)
  have init : ((aux n).range .U8).holds p (extendEnv n ρ) := byte 0
  have lit : ((Term.int 0).range .U8).holds p (extendEnv n ρ) := byteOK rfl
  simp [extra,values,copyAt,defaultAt,zero,first,byte,init,lit,Nat.add_assoc]

theorem single : ∀ t ∈ extraOne a x n, t.holds p (extendEnv n ρ) := by
  have zero : ∀ j, (aux (n+j)).val p (extendEnv n ρ) = .int 0 :=
    fun j => auxiliary (Nat.le_add_right _ _)
  have first : (aux n).val p (extendEnv n ρ) = .int 0 := zero 0
  have byte : ∀ j, ((aux (n+j)).range .U8).holds p (extendEnv n ρ) :=
    fun j => byteOK (zero j)
  have init : ((aux n).range .U8).holds p (extendEnv n ρ) := byte 0
  simp [extraOne,copyAt,defaultAt,zero,first,byte,init]

end Receipts.Reads

#print axioms Receipts.Reads.agrees
#print axioms Receipts.Reads.auxiliary
#print axioms Receipts.Reads.byteOK
#print axioms Receipts.Reads.extensions
#print axioms Receipts.Reads.single
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
