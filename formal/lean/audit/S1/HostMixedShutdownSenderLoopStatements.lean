import HostMixedShutdownSenderLoopStack
import HostMixedShutdownSenderLoopData
import HostMixedShutdownSenderHost

/-! Preserve the data phase when executing checked Core writes,
    entering the selected branch or pushing the sender loop. -/
namespace Makoto.S1.Raw.EchoBudget.Guards.SendLoop
open Schema Raw.Full Raw.Full.Goal
open HostLive.StaticFlow.CellStep
open Mutex.Accept
open WorkerTurn (Mem)
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {g f : Func} {x y z : Tag}
    {s t : Store} {m u : Mem} {a : Advice} {b : Budget}
    {k : StmtKind} {i j n len : Nat} {sp : Span} {d e : Full.Change}
    {h r : Watch} {c v : Config Block} {xs ys body : Raw.Block}
    {tail : Spine Block} {l : Loop}



theorem plain (ok : linear k = true) :
    localOp k = true ∧ locking ⟨k,i,sp⟩ = false ∧
    ((act source b c (plan p a ⟨k,i,sp⟩)).status = .running → plan p a ⟨k,i,sp⟩ = .next) := by
  cases k <;> try contradiction
  all_goals refine ⟨rfl,rfl,?_⟩
  all_goals simp only [plan,atom]
  all_goals repeat' split
  all_goals intro; first | contradiction | rfl

theorem linearStep (move : Event p g b c m h a v u r)
    (slot : p.fns[m.calls.live.fid]? = some f) (old : Below c)
    (atOp : c.live.stack = .block (⟨k,i,sp⟩::xs)::tail)
    (flat : linear k = true) (rule : Rule x k y)
    (rest : Stack y (.block xs::tail)) (facts : Facts f h x m.calls.live.store) :
    Future p f v u r := by
  have ok := plain (p := p) (a := a) (i := i) (sp := sp) (b := b) (c := line c xs tail) flat
  obtain ⟨op,go,state,seen⟩ := move.command atOp ok.2.1
  obtain ⟨id,d,exec,same⟩ := localStep slot ok.1 op
  rw [ok.2.2 go] at state seen
  change line c xs tail = v at state
  change r = h at seen
  subst v r
  refine arrive slot old id ?_ ?_ rest ?_
  · rfl
  · rfl
  rw [same]
  exact facts.step rule exec

theorem push (move : Event p g b c m h a v u r)
    (slot : p.fns[m.calls.live.fid]? = some f) (old : Below c)
    {head : Block} {inv : List Clause} {dec : List Schema.Spec} {unroll : Bool}
    (atOp : c.live.stack =
      .block (⟨.While head (.Copy 5) inv dec body unroll,1,sp⟩::xs)::tail)
    (test : Flow .ready head .test) (iter : Flow .body body .ready)
    (rest : Stack .done (.block xs::tail)) (facts : Facts f h .zero m.calls.live.store) :
    Future p f v u r := by
  obtain ⟨op,_,state,seen⟩ := move.command atOp rfl
  obtain ⟨id,d,exec,same⟩ := localStep (kind := .While head (.Copy 5) inv dec body unroll) slot rfl op
  let loop : Loop := ⟨1,head,.Copy 5,inv,dec,body⟩
  have ok : LoopOK loop := ⟨rfl,rfl,test,iter⟩
  rw [← state,seen]
  refine arrive slot old id ?_ ?_ (.top (first := true) ok rest) ?_
  · rfl
  · rfl
  rw [same]
  cases facts with
  | zero slots =>
    exact .ready (slots.keep (by simp [quiet,Calls.touched]) exec)
      ⟨.fresh 5 1,h.here,rfl,by simp [Previous.next,slots.cap]⟩

theorem host (move : Event p g b c m h a v u r)
    (slot : p.fns[m.calls.live.fid]? = some f) (old : Below c)
    {args : List Schema.Arg} (atOp : c.live.stack =
      .block (⟨.Call (some 7) (.Fn 30) args [],i,sp⟩::xs)::tail)
    (mark : marked p = true) (keep : args.all readOnly = true)
    (rest : Stack .status (.block xs::tail)) (facts : Facts f h .body m.calls.live.store) :
    Future p f v u r := by
  obtain ⟨op,go,state,seen⟩ := move.command atOp rfl
  have free (j : Nat) : Schema.Arg.Mut ⟨j,[]⟩ ∉ args := by
    intro here
    have bad := List.all_eq_true.mp keep _ here
    contradiction
  obtain ⟨id,same,⟨_,atSlot⟩,ordinary⟩ := sent (sp := sp) (site := i) rfl free mark op
  rw [ordinary] at state seen
  change line c xs tail = v at state
  change r = h at seen
  subst v r
  cases facts with
  | body slots past =>
    exact arrive slot old id rfl rfl rest (.status
      ⟨(same 4 (by decide)).trans slots.count,(same 2 (by decide)).trans slots.requested,
        slots.cap⟩ past atSlot)

#print axioms plain
#print axioms linearStep
#print axioms push
#print axioms host
end Makoto.S1.Raw.EchoBudget.Guards.SendLoop
