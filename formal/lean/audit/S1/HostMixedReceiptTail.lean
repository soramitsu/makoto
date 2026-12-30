import HostMixedReceiptTree

/-! The untouched suffix of a workspace write has two arithmetic
    subgoals. The zero branch compares a read after one write against
    the original element. In the other branch, apply the recursive
    frame at the same index, then exclude the single overwritten cell.
    Regenerate both branch tables with their actual binder order. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
open Ukehi

namespace Receipts.Visit
open NativeProof EvidenceReplay WorkspaceRows

def casesAt (condition changed unchanged : Term) : Term :=
  .bin .or (.bin .and condition changed) (.bin .and (.not condition) unchanged)

def extra (g : Obligation) (count : Nat) : List Var :=
  g.binders ++ (List.range' g.binders.length count).map fun i => ⟨i,mint,.result⟩

def extraVar (g : Obligation) (offset : Nat) : Term :=
  .var (.free (g.binders.length+offset) mint)

def zero (g : Obligation) : Obligation :=
  let i := extraVar g 0
  let original := extraVar g 1
  let updated := extraVar g 2
  let oldFirst := extraVar g 3
  let newFirst := extraVar g 4
  let quotient := extraVar g 5
  let size := (v 0 byteSlice).len
  let first := Term.bin .eq (.int 0) i
  let nonempty := Term.bin .lt (.int 0) size
  let sum := Term.bin .add oldFirst newFirst
  let product := Term.bin .mul (.int 256) quotient
  let remainder := Term.bin .sub sum product
  { g with
    binders := extra g 6
    hyps := [
      .bin .le (.int 0) remainder,.bin .le remainder (.int 255),
      .bin .le (.int 1) i,.bin .lt i size,
      .bin .or (.bin .and (.bin .le (.int 0) i) (.bin .lt i size)) (original.eq (.int 0)),
      casesAt (.bin .and first nonempty) (updated.eq (.int 1)) (updated.eq original),
      first.imp (oldFirst.eq original),.bin .or nonempty (oldFirst.eq (.int 0)),
      first.imp (newFirst.eq updated),
      casesAt nonempty (newFirst.eq (.int 1)) (newFirst.eq oldFirst),
      .bin .and (.bin .le product sum) (.bin .lt sum (.bin .add product (.int 256)))]
    claim := updated.eq original }

def remaining (g : Obligation) : Obligation :=
  let i := extraVar g 0
  let written := extraVar g 1
  let result := extraVar g 2
  let original := extraVar g 3
  let intermediate := extraVar g 4
  let size := (v 0 byteSlice).len
  let after := (v 14 byteSlice).len
  let n := v 1 usize
  let prev := Term.bin .add n (.int (-1))
  let cap := Term.int 18446744073709551615
  let maxLen := Term.int 67108864
  { g with
    binders := extra g 5
    hyps := [
      .bin .le (.int 0) size,.bin .le size maxLen,
      .bin .le (.int 0) n,.bin .le n cap,.bin .lt n size,.bin .lt n (.int 8),
      (v 2 usize).eq n,(v 4 usize).eq n,(v 5 u8).eq n,.bin .le n (.int 255),
      n.ne (.int 0),(v 12 usize).eq prev,.bin .le (.int 0) prev,.bin .le prev cap,
      .bin .le (.int 0) (v 13 u8),.bin .le (v 13 u8) (.int 255),
      .bin .le (.int 0) after,.bin .le after maxLen,after.eq size,
      .bin .le (.int 0) (v 18 u8),.bin .le (v 18 u8) (.int 255),
      (v 20 usize).eq n,.bin .lt n after,
      .bin .le (.int 0) (v 22 u8),.bin .le (v 22 u8) (.int 255),
      .bin .le (.bin .add n (.int 1)) i,.bin .lt i after,
      .bin .imp (.bin .and (.bin .le n i) (.bin .lt i after)) (result.eq intermediate),
      casesAt (n.eq i) (intermediate.eq written) (intermediate.eq original)]
    claim := result.eq original }

def make (g : Obligation) : Option (List Matrix) := do
  let h ← Order.ranked g
  let q ← Raw.Full.Goal.Cert.question id (fun _ => true) 32 h
  let width := h.binders.length + 1
  let hints : Scheduler.Hints :=
    ⟨Order.opposite width,fun _ => Order.conflicts width,fun _ => false⟩
  let (w,rows) ← MixedGoal.prepareSource q.decls q.claim q.premises 32 .disabled hints 16384
  MixedReceipt.pack w rows

def frames (g : Obligation) : Option (List Matrix) := do
  let a ← make (zero g)
  let b ← make (remaining g)
  return a ++ b

def joined : Modeled := checked frames

theorem baseValid [Meaning] (p : Schema.Program) (g : Obligation) : (zero g).Valid p := by
  intro ρ _ hs
  have lower := hs _ (List.mem_of_getElem? (show (zero g).hyps[2]? = some _ from rfl))
  have splitCase := hs _ (List.mem_of_getElem? (show (zero g).hyps[5]? = some _ from rfl))
  simp only [casesAt,
    Term.holdsOr,Term.holdsAnd,Term.holdsLe,Term.holdsEq,Term.valInt,Image.numInt] at lower splitCase
  rcases splitCase with ⟨⟨first,_⟩,_⟩ | ⟨_,same⟩
  · have eq := congrArg Image.num first
    simp only [Image.numInt] at eq
    omega
  exact same

theorem stepValid [Meaning] (p : Schema.Program) (g : Obligation) : (remaining g).Valid p := by
  intro ρ _ hs
  have lower := hs _ (List.mem_of_getElem? (show (remaining g).hyps[25]? = some _ from rfl))
  have upper := hs _ (List.mem_of_getElem? (show (remaining g).hyps[26]? = some _ from rfl))
  have frame := hs _ (List.mem_of_getElem? (show (remaining g).hyps[27]? = some _ from rfl))
  have splitCase := hs _ (List.mem_of_getElem? (show (remaining g).hyps[28]? = some _ from rfl))
  simp only [casesAt,Term.holdsOr,Term.holdsAnd,Term.holdsImp,Term.holdsLe,
    Term.holdsLt,Term.holdsEq,Term.valInt,Term.valBin,numeric,Image.numInt] at lower upper frame splitCase
  rcases splitCase with ⟨first,_⟩ | ⟨_,same⟩
  · have eq := congrArg Image.num first
    omega
  exact (frame ⟨by omega,upper⟩).trans same


end Receipts.Visit
#print axioms Receipts.Visit.baseValid
#print axioms Receipts.Visit.stepValid
#print axioms Receipts.Visit.joined
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
