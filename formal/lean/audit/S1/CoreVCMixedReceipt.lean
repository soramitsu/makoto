import CoreVCMixedTable
import CoreVCNativeIdentity

/-! No table mode input. Accept nested bodies only when the complete
regenerated inventory matches the release and each arithmetic replay
succeeds. Failed decoding, rank discovery or replay is inconclusive. -/
namespace Makoto.S1.CoreVC.Native.Mixed
open Bridge NativeProof EvidenceReplay Windows CoreJson Published
open Calls (Rank Answer)
open Calls.Mixed (Runs)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def targets (self : Nat) : Nat → List Schema.Stmt → List Nat
  | 0, _ => []
  | _+1, [] => []
  | d+1, s :: ss =>
    let tail := targets self d ss
    match s.kind with
    | .Call _ (.Fn j) .. => if j = self then tail else j :: tail
    | .If _ yes no => targets self d yes ++ targets self d no ++ tail
    | .While head _ _ _ body _ => targets self d head ++ targets self d body ++ tail
    | _ => tail

def ranks (p : Schema.Program) : Calls.Rank :=
  let rows := p.fns.zipIdx.map fun (f,i) => targets i 32 (f.body.getD [])
  let values := Auto.heights rows
  fun i => values[i]?.getD 0

/-- A conditional join may introduce more path splits than the row
count alone predicts. An underestimated bound still fails closed. -/
def estimate (g : Goal) (weights : List Weights) : Verify.Plan :=
  let plan := Auto.estimate g weights
  if weights.length > 2 then {plan with fuel := 1024} else plan

def suggest (g : Goal) (r : Receipt) : Option Verify.Plan := do
  let c ← original r.bytes
  return estimate g c.weights

def plans : List Goal → List Receipt → Option (List Verify.Plan)
  | [], [] => some []
  | g::gs, r::rs => return (← suggest g r) :: (← plans gs rs)
  | _, _ => none

def inventory (gs : List Goal) : Inventory := ⟨2,gs,gs.map Goal.lines⟩

def inspect (k : DirectAffineGoal.Kernel) (prelude : List UInt8) (x : Package) : Option Bool := do
  let doc ← Verify.parse 256 x.ofuda
  let h ← Published.decode doc
  let labels ← Identity.labels doc
  let tree ← Verify.parse 256 x.core
  let p ← Schema.decode tree
  let gs ← Calls.Mixed.regenerate p (ranks p) 32
  let rs ← attach x.files h.rows
  let ps ← plans gs rs
  return decide (CoreBytes.encode 256 doc = some (Verify.packBytes x.ofuda) ∧
      CoreBytes.encode 256 tree = some (Verify.packBytes x.core) ∧ Published.Aligned x.files h.rows gs ∧
      Identity.Bound prelude x labels h gs) &&
    formatted (inventory gs) && Verify.series k h.base gs rs ps

def check (k : DirectAffineGoal.Kernel) (prelude : List UInt8) (x : Package) :=
  (inspect k prelude x).getD false

variable {k : DirectAffineGoal.Kernel} {prelude : List UInt8} {x : Package}

/-- No expected goals, ledger, plans, valuations or digest premises.
The quantified correctness property includes uncalled procedures. -/
theorem sound (ok : check k prelude x = true) :
    ∃ doc h d p gs rs,
      Verify.parse 256 x.ofuda = some doc ∧
      CoreBytes.Projected (Verify.packBytes x.ofuda) Published.decode h ∧
      Identity.labels doc = some d ∧ clean doc h.rows.length = true ∧
      CoreBytes.Projected (Verify.packBytes x.core) Schema.decode p ∧
      Calls.Mixed.regenerate p (ranks p) 32 = some gs ∧
      Identity.Bound prelude x d h gs ∧ Published.Aligned x.files h.rows gs ∧ Associated x.files h.rows rs ∧
      gs.length = rs.length ∧ (rs.map Receipt.bytes).Nodup ∧
      (rs.map Receipt.bytes).mapM identityOf = some (sequenceOf h.base gs rs) ∧
      Each (Certified k h.base) gs rs ∧ Valid gs ∧ Calls.Mixed.Checked p 32 := by
  have pass : inspect k prelude x = some true := by
    unfold check at ok
    cases h : inspect k prelude x <;> simp [h] at ok ⊢
    exact ok
  simp only [inspect,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,Bool.and_eq_true,decide_eq_true_eq] at pass
  obtain ⟨doc,read,h,decoded,d,labels,tree,_,p,program,gs,regen,rs,files,ps,_,
    ⟨⟨left,right,alignment,ids⟩,fmt⟩,replay⟩ := pass
  have each := (Verify.complete_list replay).2
  have valid := all_valid each
  obtain ⟨count,unique,rows⟩ := ledger fmt each
  have good := Calls.Mixed.sound
    ((Calls.Mixed.accepted_iff (ds := p) (r := ranks p) (n := 32) (inv := inventory gs)).mpr ⟨regen,fmt⟩) valid
  exact ⟨doc,h,d,p,gs,rs,read,⟨256,doc,left,decoded⟩,labels,(decoded_clean decoded).1,
    ⟨256,tree,right,program⟩,regen,ids,alignment,attached files,count,unique,rows,each,valid,good⟩

theorem total (ok : check k prelude x = true) :
    (∃ p, CoreBytes.Projected (Verify.packBytes x.core) Schema.decode p) ∧
    ∀ p, CoreBytes.Projected (Verify.packBytes x.core) Schema.decode p →
      ∀ i f, 5 ≤ i → p.entry ≠ some i → p.fns[i]? = some f →
        ∃ b, body f = some b ∧ ∀ args, Admitted f b args →
          ∃ t v, Answer f b args t v ∧ ∀ out, Runs p i args out ↔ out = (t,v) := by
  obtain ⟨_,_,_,p,_,_,_,_,_,_,read,_,_,_,_,_,_,_,_,_,good⟩ := sound ok
  refine ⟨⟨p,read⟩,?_⟩
  intro q seen i f idx other pos
  cases read.unique seen
  have h := good.2 i f pos
  rw [if_neg (Nat.not_lt.mpr idx),if_neg (fun e => other (beq_iff_eq.mp e))] at h
  obtain ⟨b,decoded,_⟩ := h.2
  exact ⟨b,decoded,fun _ adm => Calls.Mixed.outcome good idx other pos decoded adm⟩

#print axioms sound
#print axioms total
end Makoto.S1.CoreVC.Native.Mixed
