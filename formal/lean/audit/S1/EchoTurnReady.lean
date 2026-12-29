import EchoTurnSite
import HostTicketClear

/-! At every outer guard the buffer agrees with its mathematical
    prefix, the two host destinations are available, and only index
    locals can be destinations of earlier checks. -/
namespace Makoto.S1.HostLive.StaticFlow.Worker.Turn
open Schema Raw Full Goal
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {s t mid : Store} {m : Calls.State} {obs : Machine.Obs}
    {fd parent : Int} {n u fuel : Nat} {xs : List Int} {b : Budget} {base : Meaning}
    {w z : IOState obs} {out : EchoBuffer.Result (IOState obs)}

variable {d : Code}

structure Ready (d : Code) (s : Store) (fd parent : Int) (xs : List Int) (u n : Nat) : Prop where
  round : EchoStart.Round s fd (EchoReceive.bytes xs) u n
  data : EchoBuffer.Ready xs u
  saved : s.locals[3]? = some (EchoCounter.word parent)
  width : 37 < s.locals.length
  vacant : available s 33 = true
  types : TicketTypes d.fn s

theorem Site.ticket (site : Site p d) (types : TicketTypes d.fn s) :
    clear s 11 (some 4) = true ∧ clear s 33 none = true := by
  have receive := site.exit.receive
  simp only [EchoReceive.declared,Bool.and_eq_true] at receive
  have close := site.exit.close.shape
  simp only [EchoClose.layout,Bool.and_eq_true] at close
  obtain ⟨ds,slot,dsTy⟩ := resultNotUsize receive.1.1.2
  obtain ⟨dc,slotC,dcTy⟩ := resultNotUsize close.1.1.2
  have arr := receive.1.1.1.1.1.1.2
  simp only [EchoReceive.localType,Option.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at arr
  obtain ⟨da,slotA,_,daTy⟩ := arr
  constructor
  · refine List.all_eq_true.mpr ?_
    intro z mem
    obtain ⟨arg,dec,ty⟩ := types z mem
    have h11 : z.dst ≠ 11 := by
      intro eq
      rw [eq,slot] at dec
      cases dec
      exact dsTy ty
    have h4 : z.dst ≠ 4 := by
      intro eq
      rw [eq,slotA] at dec
      cases dec
      rw [daTy] at ty
      contradiction
    simp [h11,h4]
  · refine List.all_eq_true.mpr ?_
    intro z mem
    obtain ⟨arg,dec,ty⟩ := types z mem
    have h33 : z.dst ≠ 33 := by
      intro eq
      rw [eq,slotC] at dec
      cases dec
      exact dcTy ty
    simp [h33]

theorem Site.initialized (site : Site p d) (active : m.live.fid = 7) (views : m.live.views = [])
    (signed : Data.inRange .I64 fd = true) (parent : Int) (w : IOState obs) :
    EchoReceive.Trace p (EchoStart.initOps d.body.loop)
      ⟨Machine.put m (EchoStart.entry fd parent),w.world,w.tape⟩
      ⟨Machine.put m (EchoStart.initialized fd parent),w.world,w.tape⟩ ∧
    Ready d (EchoStart.initialized fd parent) fd parent initial 0 0 := by
  obtain ⟨trace,round⟩ := EchoStart.startup (w := w.world) (rs := w.tape)
    (site.bridge.caller active views) signed parent d.body.loop
  have same : EchoReceive.bytes initial = EchoStart.bytes 4096 := by
    simp only [EchoReceive.bytes,initial,List.map_replicate,EchoStart.bytes]
    rfl
  rw [← same] at round
  exact ⟨trace,round,Worker.empty,rfl,by simp [EchoStart.initialized,EchoStart.used,EchoStart.allocated,
    EchoStart.entry,EchoReceive.put],rfl,TicketTypes.empty rfl⟩

#print axioms Site.ticket
#print axioms Site.initialized
end Makoto.S1.HostLive.StaticFlow.Worker.Turn
