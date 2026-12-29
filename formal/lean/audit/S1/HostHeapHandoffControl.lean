import HostHeapHandoffRun

/-! Compose a charged statement with its actual cursor successor. The
    same rule covers a next instruction, a direct call and a return
    that resumes its saved continuation. -/
namespace Makoto.S1.HostReserve.Shared.Handoff
open Schema Raw Full Raw.Full.SharedHeap Alias
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192


abbrev pc := StaticBox.Across.point

variable {p : Schema.Program} {f : Func} {a : Interface} {o : Heap.Oracle}
    {s t last : Scope} {x y : Window} {k : Spine Window} {rest : Block}
    {fid tick ticks frames site : Nat} {sp : Span} {op : StmtKind}
    {saved : List (Raw.Frame Window)} {d : Config Window} {mark : Mark}

theorem advance
    (pos : machine.rest x = ⟨op,site,sp⟩::rest)
    (found : machine.fetch x = some (⟨op,site,sp⟩,y))
    (reply : perform a o p f s op = .ok {data := t})
    (noBranch : ∀ arms v, op ≠ .Switch v arms)
    (kept : SharedHeap.Kept s.mem t.mem)
    (slots : t.mem.data.store.locals = (blank (layout f t.child)).locals)
    (paid : s.mem.data.store.retired <:+ t.mem.data.store.retired)
    (cost : d.ticks = tick+1)
    (jump : ∀ b, 2 ≤ b.depth → tick < b.steps →
      step machine p b {} (pc fid x k saved tick) = ⟨mark,.running,d⟩)
    (room : tick+1 ≤ ticks)
    (after : Run p f a o d t last ticks frames) :
    Run p f a o (pc fid x k saved tick) s last ticks (frames+1) := by
  refine precede (advice := {}) (mark := mark) ?_ ?_
    (validStep kept slots paid) kept.1 (cost.symm ▸ room) ?_ ?_ after
  · change effectAt machine (engine a o) p f s (.block x::k) = _
    rw [effectAt,found]
    exact reply
  · simp only [Full.policy,pc,StaticBox.Across.point,erase,eraseFrame,List.map_cons,eraseCont,pos]
    cases op <;> first | exact (noBranch _ _ rfl).elim | simp
  · intro b _
    simp [spent,pc,StaticBox.Across.point,found,cost,Nat.lt_succ_iff]
  · intro b depth time
    rw [cost] at time
    exact jump b depth time

theorem ordinary
    (pos : machine.rest x = ⟨op,site,sp⟩::rest)
    (found : machine.fetch x = some (⟨op,site,sp⟩,y))
    (reply : perform a o p f s op = .ok {data := t})
    (noBranch : ∀ arms v, op ≠ .Switch v arms)
    (kept : SharedHeap.Kept s.mem t.mem)
    (slots : t.mem.data.store.locals = (blank (layout f t.child)).locals)
    (emptyPaid : s.mem.data.store.retired = [])
    (plain : plan p {} ⟨op,site,sp⟩ = .next)
    (room : tick+1 ≤ ticks)
    (after : Run p f a o (pc fid y k saved (tick+1)) t last ticks frames) :
    Run p f a o (pc fid x k saved tick) s last ticks (frames+1) := by
  refine advance (mark := .next) pos found reply noBranch kept slots
    (by rw [emptyPaid]; exact List.nil_suffix) rfl ?_ room after
  intro b _ time
  rw [Static.fetched' (k := k) (c := pc fid x k saved tick) (b := b) rfl found time rfl,plain]
  rfl

theorem carried {r t : State} {active : Option Func}
    (eff : effect p (active.getD f) a o r op = some t)
    (basic : user op = none)
    (noBranch : ∀ arms v, op ≠ .Switch v arms) (noReturn : ∀ v, op ≠ .Return v) :
    perform a o p f ⟨active,r⟩ op = .ok {data := ⟨active,t⟩} := by
  have simple : Alias.perform a o p (active.getD f) r op = .ok {data := t} := by
    cases op <;> first
      | exact (noBranch _ _ rfl).elim
      | exact (noReturn _ rfl).elim
      | simp only [Alias.perform,Shared.perform,eff]
  cases active with
  | none =>
    change Alias.perform a o p f r op = _ at simple
    simp only [perform,basic,simple]
    rfl
  | some g =>
    change Alias.perform a o p g r op = _ at simple
    cases op <;> first
      | exact (noReturn _ rfl).elim
      | (simp only [perform,simple]; rfl)

#print axioms advance
#print axioms ordinary
#print axioms carried
end Makoto.S1.HostReserve.Shared.Handoff
