import EchoCloseLiveRun

/-! The same selected old atomic word drives the local writeback and
    the projected task move. Only the nonzero parent path gives a wake. -/
namespace Makoto.S1.EchoClose
open Schema Raw HostLive Tasks EchoCounter EchoWake
open Full hiding word
set_option autoImplicit false
set_option maxHeartbeats 4000000

def liveSlots (s : Store) (socket parent : Int) : Bool :=
  decide (s.locals[0]? = some (number socket .I64)) && Data.inRange .I64 socket &&
  decide (s.locals[3]? = some (word parent)) && available s 33 && clear s 33 none &&
  decide (37 < s.locals.length) && s.locals.all (fun v => v.owners.isEmpty)

variable {p : Schema.Program} {f : Func} {sp : Nat → Span} {code : Raw.Block} {s : Store}
    {socket parent : Int} {obs : Host.Observe Inputs} {r : Host.Reply} {w : Effects.World}
    {d : Context} {a : EchoCounter.Site → Stmt} {u : ServicePool} {z : Stage} {i t : Nat}

theorem checkedLive : liveSlots s socket parent = true ↔ Live s socket parent := by
  simp only [liveSlots,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.isEmpty_iff]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨read,fit⟩,waiter⟩,slot⟩,tickets⟩,size⟩,owners⟩
    exact ⟨read,fit,waiter,slot,tickets,size,fun _ _ found => owners _ (List.mem_of_getElem? found)⟩
  · intro h
    refine ⟨⟨⟨⟨⟨⟨h.socketAt,h.signed⟩,h.parentAt⟩,h.open33⟩,h.tickets⟩,h.capacity⟩,?_⟩
    intro v mem
    obtain ⟨j,found⟩ := List.mem_iff_getElem?.mp mem
    exact h.free j v found

theorem Bundle.wakeLive (h : Bundle p f sp code a) (start : Live s socket mainId)
    (reply : ValidReply obs socket r) (bound : d.limit ≤ ceiling) (pos : 0 < d.id)
    (running : Active d ⟨u,z⟩) (worker : u.tasks.read i = some (.live t .serve))
    (m : SharedCells.Handle) :
    Raw.plan p {condition := decide ((mainId : Int) ≠ 0)} (conditional sp) =
      .enter [⟨notify,56,sp 56⟩] ∧
    Released f m (EchoShared.counter d.id d.cell) ∧
    ∃ x, LiveDone p f s w obs r mainId x ∧ Projected d u z i t m sp x := by
  obtain ⟨x,proof⟩ := projected ⟨bound,pos,h.recognized⟩ running worker m sp
  exact ⟨rfl,released h.roots _ _,x,start.steps h.shape reply proof.fits,proof⟩

theorem Bundle.noParentLive (h : Bundle p f sp code a) (start : Live s socket 0)
    (reply : ValidReply obs socket r) (bound : d.limit ≤ ceiling) (pos : 0 < d.id)
    (running : Active d ⟨u,z⟩) (worker : u.tasks.read i = some (.live t .serve))
    (m : SharedCells.Handle) :
    Raw.plan p {condition := decide ((0:Int) ≠ 0)} (conditional sp) = .enter [] ∧
    Released f m (EchoShared.counter d.id d.cell) ∧
    ∃ x, LiveDone p f s w obs r 0 x ∧
      u.cells.read d.id = some ⟨.atomic,d.cell,word x⟩ ∧
      Move d ⟨u,z⟩ ⟨served d u i t x,z⟩ ∧
      (served d u i t x).cells.read d.id = some ⟨.atomic,d.cell,word (wrap false 64 (x+1))⟩ := by
  obtain ⟨x,proof⟩ := projected ⟨bound,pos,h.recognized⟩ running worker m sp
  exact ⟨rfl,released h.roots _ _,x,start.steps h.shape reply proof.fits,proof.before,
    proof.counted,proof.afterFetch⟩

#print axioms checkedLive
#print axioms Bundle.wakeLive
#print axioms Bundle.noParentLive
end Makoto.S1.EchoClose
