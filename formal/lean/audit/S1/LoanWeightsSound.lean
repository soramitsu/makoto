import LoanWeights

namespace Makoto.S1.Bridge.LoanGoals.LoanWeights
open CoreVC.Native NativeProof EvidenceReplay HostMatrixSource
set_option autoImplicit false

abbrev Signed := List (List (List Int))
abbrev Prepared := Option (Nat × Branches)

def full (b : Expanded) (rs : Signed) : Prepared := do
  guard (rs.all (fun m => m.all (fun r => r.length == b.binders.length + 1)))
  return (b.binders.length, Prefix.concrete rs)

def prepare (s : CoreVC.Native.Input) : Prepared :=
  MixedGoal.prepareSource s.ctx.ds s.claim s.ps s.depth .disabled s.hints s.fuel

def issued (p : Prepared) (us : List Weights) : Option (List Dispatch) := do
  let ms ← pack p
  guard (ms.length = us.length)
  return (ms.zip us).map (fun (m,u) => build m u)

def quick (f : Nat) (ns : List Matrix) (vs : List Weights) :=
  !ns.isEmpty && ns.length == vs.length &&
  vs.all (fun v => v.all (fun w => w.toNat < 2^63)) &&
  (ns.zip vs).all (fun (n,v) => ShortReplay.quick f n v)

/-- Re-run the audited checker on every projected branch. The smaller
source is regenerated in Lean and must coincide exactly with the result
of erasing the aggregate slots, including all zero-weight scalar rows. -/
def check (b : Expanded) (p : Prepared) (us : List Weights) (q : Prepared) (f : Nat) :
    Option Unit := do
  let ms ← pack p
  let ns ← pack q
  let vs ← project (columns b) ms us ns
  guard (quick f ns vs)

theorem invokes (k : DirectAffineGoal.Kernel) {f width : Nat} {rows : Branches}
    {ns : List Matrix} {vs : List Weights} (matchRows : MixedReceipt.pack width rows = some ns)
    (ok : quick f ns vs = true) :
    MixedReceipt.check k f width rows vs = true := by
  unfold MixedReceipt.check
  rw [matchRows]
  change (!ns.isEmpty && ns.length == vs.length &&
    vs.all (fun v => v.all (fun w => w.toNat < 2^63)) &&
    (ns.zip vs).all (fun (n,v) => MixedReceipt.invoke k f n v)) = true
  simp only [quick,Bool.and_eq_true] at ok ⊢
  refine ⟨ok.1, List.all_eq_true.mpr ?_⟩
  rintro ⟨n,v⟩ mem
  exact ShortReplay.successful k f n v (List.all_eq_true.mp ok.2 _ mem)

theorem accepted (k : DirectAffineGoal.Kernel) {g : Goal} {s : CoreVC.Native.Input}
    {ns : List Matrix} {vs : List Weights}
    (bs : s.ctx.bs = g.binders)
    (claim : Link s.ctx s.depth .formula g.claim s.claim)
    (hyps : Each (Link s.ctx s.depth .formula) g.hyps s.ps)
    (packed : pack (prepare s) = some ns)
    (ok : quick s.kernelFuel ns vs = true) : g.valid := by
  cases h : prepare s with
  | none => rw [h] at packed; contradiction
  | some pair =>
    obtain ⟨width,rows⟩ := pair
    rw [h] at packed
    intro ρ fit holds
    rw [← bs] at fit
    apply (claim.proposition fit).mpr
    exact MixedReceipt.checked_source s.ctx.ds s.claim s.ps s.depth .disabled s.hints s.fuel
      width rows h k s.kernelFuel vs (invokes k packed ok)
      (assignAt s.ctx ρ) (CoreVC.Native.typed s.ctx ρ) (premises hyps fit holds)

def Projected (b : Expanded) (p : Prepared) (us : List Weights)
    (s : CoreVC.Native.Input) : Prop :=
  ∃ ms ns vs, pack p = some ms ∧ pack (prepare s) = some ns ∧
    Ordered (columns b) ms us ns vs ∧ quick s.kernelFuel ns vs = true

theorem project_checked (k : DirectAffineGoal.Kernel) {g : Goal}
    {s : CoreVC.Native.Input} {b : Expanded} {is : List Nat}
    {p q : Prepared} {us : List Weights}
    (bs : s.ctx.bs = g.binders)
    (claim : Link s.ctx s.depth .formula g.claim s.claim)
    (hyps : Each (Link s.ctx s.depth .formula) g.hyps s.ps)
    (eqn : pack (prepare s) = pack q)
    (same : matchesGoal g b is = true)
    (ok : check b p us q s.kernelFuel = some ()) :
    Projected b p us s ∧ Valid b := by
  simp only [check,bind,Option.bind_eq_some_iff] at ok
  obtain ⟨ms,mm,ns,nn,vs,sync,qk⟩ := ok
  have good : quick s.kernelFuel ns vs = true := by simpa [guard] using qk
  have eq := eqn.trans nn
  exact ⟨⟨ms,ns,vs,mm,eq,ordered sync,good⟩,
    transport same (accepted k bs claim hyps eq good)⟩

/-- Both executions use the weight vector decoded from the same file.
The full host calls are checked at the observed width. The scalar theorem
consumes the order-preserving projection of that very vector. -/
structure Witness (k : DirectAffineGoal.Kernel) (e : Expected) (raw : Bytes)
    (us : List Weights) (rs : Signed) (calls : List Dispatch)
    (s : CoreVC.Native.Input) (item : Expanded × List Nat) : Prop where
  name : e.id = item.1.id
  placement : places item.1 = item.2
  decoded : EvidenceRead.read raw = some (direct e us)
  wire : EvidenceWire.canonical (direct e us) = some raw
  host : issued (full item.1 rs) us = some calls
  executed : MixedReceipt.replayPrepared (full item.1 rs) k 8192 original e raw = some ()
  projected : Projected item.1 (full item.1 rs) us s
  valid : Valid item.1

theorem witness (k : DirectAffineGoal.Kernel) {e : Expected} {raw : Bytes} {us : List Weights}
    {rs : Signed} {calls : List Dispatch} {s : CoreVC.Native.Input} {item : Expanded × List Nat}
    {g : Goal} {q : Prepared}
    (name : e.id = item.1.id) (placement : places item.1 = item.2)
    (decoded : EvidenceRead.read raw = some (direct e us))
    (wire : EvidenceWire.canonical (direct e us) = some raw)
    (profile : e.profile = EvidenceSource.profile4) (limit : raw.length ≤ EvidenceSource.byteLimit)
    (host : issued (full item.1 rs) us = some calls)
    (actual : ShortWire.verify 8192 (full item.1 rs) us = some ())
    (bs : s.ctx.bs = g.binders)
    (claim : Link s.ctx s.depth .formula g.claim s.claim)
    (hyps : Each (Link s.ctx s.depth .formula) g.hyps s.ps)
    (eqn : pack (prepare s) = pack q)
    (same : matchesGoal g item.1 item.2 = true)
    (ok : check item.1 (full item.1 rs) us q s.kernelFuel = some ()) :
    Witness k e raw us rs calls s item := by
  have route : original raw = some (direct e us) := by
    unfold original
    rw [decoded]
    cases e
    simp only at profile
    subst_vars
    rfl
  obtain ⟨projection,valid⟩ := project_checked k bs claim hyps eqn same ok
  exact ⟨name,placement,decoded,wire,host,ShortWire.replay route wire limit actual,projection,valid⟩

end Makoto.S1.Bridge.LoanGoals.LoanWeights
