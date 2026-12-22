import CoreVCNativeReader

/-! Synthesize all replay advice from the input packet. The resulting
candidate still passes through the ordinary verifier. Term IDs here
are local to the regenerated proof and need not be the IDs of a
production observer. This file changes no production selectors. -/
namespace Makoto.S1.CoreVC.Native.Auto
open Bridge NativeProof EvidenceReplay Windows Verify
set_option autoImplicit false
set_option maxHeartbeats 3000000

/-- Both arms contribute to the static ranking. Ignore only direct
self edges, which the recursive generator checks by explicit descent. -/
def targets (self : Nat) : Nat → List Schema.Stmt → List Nat
  | 0, _ => []
  | _+1, [] => []
  | d+1, s :: ss =>
    let tail := targets self d ss
    match s.kind with
    | .Call _ (.Fn j) .. => if j = self then tail else j :: tail
    | .If _ yes no => targets self d yes ++ targets self d no ++ tail
    | _ => tail

def update (rows : List (List Nat)) (ranks : List Nat) : List Nat :=
  rows.map fun edges =>
    edges.foldl (fun rank j => max rank ((ranks[j]?).getD 0 + 1)) 0

def heights (rows : List (List Nat)) : List Nat :=
  Nat.repeat (update rows) rows.length []

def ranks (p : Schema.Program) : Calls.Rank :=
  let rows := p.fns.zipIdx.map fun (f,i) => targets i 32 (f.body.getD [])
  let values := heights rows
  fun i => values[i]?.getD 0

def hasLoop (p : Schema.Program) : Bool :=
  p.fns.any fun f => f.body.any fun ss =>
    ss.any fun s => match s.kind with | .While .. => true | _ => false

/-- The recursive mode includes ordinary calls. Nested loops and mixed
call/loop procedures remain subject to the underlying table restrictions. -/
def mode (p : Schema.Program) : Mode :=
  if hasLoop p then .loops else .recursive (ranks p)

/-- A single matrix with at least two rows can suggest a contradictory
pair. A lone row cannot contain such a pair. All selected rows still
have to pass the arithmetic check. The budgets use the same estimator
as the short replay. An underestimate can only cause rejection. -/
def estimate (g : Goal) (weights : List Weights) : Plan :=
  let stop := match weights with
    | [ws] => if ws.length > 1 then some ws.length else none
    | _ => none
  let rows := (weights.map List.length).sum
  let active := weights.foldl (fun m ws => max m (ws.countP (fun w => w.toNat != 0))) 0
  let cost := (g.binders.length + 1) * (37 * active + 27) + 23
  ⟨List.range g.binders.length,32,stop,if rows > 128 then 1024 else 256,
    if cost ≤ 4096 then 4096 else 8192⟩

def suggest (g : Goal) (r : Receipt) : Option Plan := do
  let c ← original r.bytes
  return estimate g c.weights

def plans : List Goal → List Receipt → Option (List Plan)
  | [], [] => some []
  | g::gs, r::rs => return (← suggest g r) :: (← plans gs rs)
  | _, _ => none

def inspect (k : DirectAffineGoal.Kernel) (x : Packet) : Option Bool := do
  let tree ← Verify.parse 256 x.core
  let p ← Schema.decode tree
  let m := mode p
  let gs ← m.goals p 32
  let opts ← plans gs x.receipts
  return Verify.accepts k m 32 x ⟨256,tree,opts⟩

def check (k : DirectAffineGoal.Kernel) (x : Packet) : Bool := (inspect k x).getD false

variable {k : DirectAffineGoal.Kernel} {x : Packet}

theorem verified (ok : check k x = true) :
    ∃ p opts, CoreBytes.Projected (packBytes x.core) Schema.decode p ∧
      Verify.check k (mode p) 32 256 x opts = true := by
  have yes : inspect k x = some true := by
    unfold check at ok
    cases h : inspect k x <;> simp [h] at ok
    rw [ok]
  simp only [inspect,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at yes
  obtain ⟨tree,read,p,dec,_,_,opts,_,accepted⟩ := yes
  exact ⟨p,opts,⟨256,tree,(verify_iff.mp accepted).1,dec⟩,check_iff.mpr ⟨tree,read,accepted⟩⟩

theorem sound (ok : check k x = true) :
    ∃ p gs, (∀ q, CoreBytes.Projected (packBytes x.core) Schema.decode q ↔ q = p) ∧
      (mode p).goals p 32 = some gs ∧ x.rules = 2 ∧ x.statements = gs.map Goal.lines ∧
      gs.length = x.receipts.length ∧ Valid gs ∧ (mode p).Checked p 32 := by
  obtain ⟨p,opts,read,accepted⟩ := verified ok
  obtain ⟨q,gs,seen,h⟩ := Verify.checked accepted
  cases (seen p).mp read
  exact ⟨_,gs,seen,h⟩

theorem rank_controls :
    heights [[2],[],[1]] = [2,0,1] ∧ heights [[1],[0]] = [2,2] ∧
    heights [[]] = [0] := by decide +kernel

#print axioms verified
#print axioms sound
#print axioms rank_controls

end Makoto.S1.CoreVC.Native.Auto
