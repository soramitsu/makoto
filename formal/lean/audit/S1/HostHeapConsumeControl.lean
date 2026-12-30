import HostHeapConsumeRun

/-! A single fetched statement, with the same tick accounting for an
    ordinary step, a descent into the callee or a return to the caller. -/
namespace Makoto.S1.HostReserve.Shared.Consume
open Schema Raw Full Raw.Full.SharedHeap
open Alias (blank)
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {a : Interface} {o : Heap.Oracle} {j : Job}
    {s t : Scope} {x y z : Window} {k : Spine Window} {rest : Block}
    {fid tick ticks frames site : Nat} {sp : Span} {op : StmtKind}
    {saved : List (Raw.Frame Window)} {d : Config Window} {mark : Mark}
    {post next : Post} {r v : State}

theorem advance
    (pos : machine.rest x = ⟨op,site,sp⟩::rest)
    (found : machine.fetch x = some (⟨op,site,sp⟩,y))
    (reply : perform a o p f s op = .ok {data := t})
    (noBranch : ∀ arms w, op ≠ .Switch w arms)
    (valid : Full.valid (engine a o) p f s t) (safe : Good t.mem)
    (stock : s.mem.data.stock.length ≤ t.mem.data.stock.length+1)
    (cost : d.ticks = tick+1)
    (jump : ∀ b, 2 ≤ b.depth → tick < b.steps →
      step machine p b {} (pc fid x k saved tick) = ⟨mark,.running,d⟩)
    (room : tick+1 ≤ ticks)
    (extend : ∀ xs last, next xs last → post (t::xs) last)
    (after : Run p f a o d t ticks frames next) :
    Run p f a o (pc fid x k saved tick) s ticks (frames+1) post := by
  refine precede (advice := {}) (mark := mark) ?_ ?_ valid safe (cost.symm ▸ room) stock
    ?_ ?_ extend after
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

theorem ordinary (pos : machine.rest x = ⟨op,site,sp⟩::rest)
    (found : machine.fetch x = some (⟨op,site,sp⟩,y))
    (reply : perform a o p f s op = .ok {data := t})
    (noBranch : ∀ arms w, op ≠ .Switch w arms)
    (valid : Full.valid (engine a o) p f s t) (safe : Good t.mem)
    (stock : s.mem.data.stock.length ≤ t.mem.data.stock.length+1)
    (plain : plan p {} ⟨op,site,sp⟩ = .next)
    (room : tick+1 ≤ ticks)
    (extend : ∀ xs last, next xs last → post (t::xs) last)
    (after : Run p f a o (pc fid y k saved (tick+1)) t ticks frames next) :
    Run p f a o (pc fid x k saved tick) s ticks (frames+1) post := by
  refine advance (mark := .next) pos found reply noBranch valid safe stock rfl ?_ room extend after
  intro b _ time
  rw [Static.fetched' (k := k) (c := pc fid x k saved tick) (b := b) rfl found time rfl,plain]
  rfl

theorem callerEffect (eff : effect p f a o r op = some v)
    (noReturn : ∀ arg, op ≠ .Return arg)
    (next : plan p {} ⟨op,site,sp⟩ = .next) :
    perform a o p f (home r) op = .ok {data := home v} := by
  have planOk : plan p {} ⟨op,0,⟨0,0,0⟩⟩ = .next := by
    cases op <;> first | exact next | contradiction
  have localStep : Shared.perform a o p f r op = .ok {data := v} := by
    cases op <;> first | exact (noReturn _ rfl).elim | simp only [Shared.perform,eff]
  change outside a o p f r op = _
  rw [outside,planOk,localStep]
  rfl

theorem childEffect (eff : effect p j.fn a o r op = some v) (noReturn : ∀ arg, op ≠ .Return arg) :
    perform a o p f (inner j r) op = .ok {data := inner j v} := by
  have ran : Export.perform a o p j.fn r op = .ok {data := v} := by
    cases op <;> first | exact (noReturn _ rfl).elim | simp only [Export.perform,eff]
  simp only [perform,inner,ran]
  rfl

#print axioms ordinary
#print axioms callerEffect
#print axioms childEffect
end Makoto.S1.HostReserve.Shared.Consume
