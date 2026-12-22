import IntegratedProtocol

/-! An alternative driver acknowledges tag requests without changing
    stored tags. Visible data bytes, registers, and the first failure
    match the logical tag driver for request-based fault tests. -/
namespace NiuePay.IntegratedSilent
open IntegratedMemory IntegratedCursor IntegratedStage IntegratedStart IntegratedStore
     IntegratedStream IntegratedRun IntegratedFinal IntegratedProtocol
set_option autoImplicit false

abbrev Tags := Addr → Tag

def erased (tags : Tags) (m : World) : World :=
  {m with mem := {m.mem with tags := tags}}

def skip (m : World) (q : Request) :=
  match q with
  | .tag _ _ => m
  | _ => execute m q

def silent (fail : Request → Bool) : Driver World Request := fun q m =>
  if fail q then .raised q m else .returned (skip m q)

def eraseResult (tags : Tags) : Result World Request → Result World Request
  | .returned w => .returned (erased tags w)
  | .raised q w => .raised q (erased tags w)
  | .cutoff => .cutoff
  | .assertion => .assertion

theorem step (tags : Tags) (q : Request) (w : World) :
    skip (erased tags w) q = erased tags (execute w q) := by cases q <;> rfl

theorem trace (fail : Request → Bool) (ops : List Request) (tags : Tags) (w : World) :
    perform (silent fail) ops (erased tags w) =
      eraseResult tags (perform (drive (fun q _ => fail q)) ops w) := by
  induction ops generalizing w with
  | nil => rfl
  | cons q rest ih =>
    cases f : fail q <;>
      simp [perform,silent,drive,f,IntegratedStream.resume,step,ih,eraseResult]

def replay (i : Input) (fail : Request → Bool) (fuel : Nat) (m : World) :=
  (generated i).map fun v =>
    let w := install m v
    runRows (fromRegs i w) ⟨false,i.src.setWidth 8,w.flags⟩ (silent fail) fuel (head w) w

theorem erasure (i : Input) (fail : Request → Bool) (fuel : Nat) (enough : rounds i ≤ fuel)
    (m : World) :
    replay i fail fuel m =
      (stages i (fun q _ => fail q) fuel m).map (eraseResult m.mem.tags) := by
  rw [projection i _ fuel enough]
  by_cases ok : Valid i
  · rw [correspondence i ok,replay,writeback i ok]
    let w := initial i m
    change some (runRows (fromRegs i w) ⟨false,i.src.setWidth 8,w.flags⟩
      (silent fail) fuel (issued i (prepare i).total) (erased m.mem.tags w)) = _
    rw [control,evaluated,prepared i ok _ _ _ _ enough,trace]
    simp only [w,Option.map_some,IntegratedOutcome.main,prepared i ok _ _ _ _ enough]
  · simp [replay,(rejected i).mpr ok,(refused i _ _ _).mpr ok]

theorem successful (i : Input) (ok : Valid i) (m : World) :
    ∃ logical physical : World, Post i m logical ∧
      replay i (fun _ => false) (rounds i) m = some (.returned physical) ∧
      physical.regs = logical.regs ∧ physical.flags = logical.flags ∧
      physical.mem.data = logical.mem.data ∧ physical.mem.tags = m.mem.tags := by
  obtain ⟨w,h,post⟩ := success i ok m
  rw [erasure _ _ _ (Nat.le_refl _),h]
  exact ⟨w,erased m.mem.tags w,post,rfl,rfl,rfl,rfl,rfl⟩

#print axioms step
#print axioms trace
#print axioms erasure
#print axioms successful
end NiuePay.IntegratedSilent
