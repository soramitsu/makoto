import HostCellOptionResumed

/-! A decoded launch does not transfer control out of the loop.
    Both clones must be bodyless. The three remaining instructions
    are two local moves and the spawn. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Configured.Reply
open Schema Raw.Full Mutex.Accept
open Mutex (Start)
open Constructor.Entry.Dispatch.Rules.Levels
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8192

variable {p : Schema.Program} {b worker : Raw.Budget} {q u c v : Start}
    {body : Raw.Block} {l : Raw.Loop} {outer : Raw.Window} {i n k : Nat}
    {j : Post.Task} {ops : List EchoShared.Op} {op : EchoShared.Op}
    {xs : List Nat} {level minimum slice : Nat}

def linear (p : Schema.Program) : EchoShared.Op → Bool
  | .copy _ _ index _ => p.fns[index]?.any fun f => f.body.isNone
  | .move .. | .spawn .. => true
  | _ => false

theorem next {s : Stmt} (read : EchoShared.instruction s = some op)
    (plain : linear p op = true) : Raw.plan p {} s = .next := by
  unfold EchoShared.instruction at read
  split at read <;> try contradiction
  all_goals try cases read
  all_goals try contradiction
  all_goals try rfl
  all_goals try simp [Option.bind_eq_some_iff,Calls.guarded] at read
  all_goals try
    simp only [linear,Option.any_eq_true,Option.isNone_iff_eq_none] at plain
    obtain ⟨f,idx,empty⟩ := plain
    simp [Raw.plan,Raw.invoke,idx,empty]
  obtain ⟨_,_,_,_,_,rfl⟩ := read
  contradiction

def cursor (body : Raw.Block) (l : Raw.Loop) (outer : Raw.Window) (i n : Nat) :
    Raw.Config Raw.Window :=
  ⟨⟨10,[.block ⟨body,i⟩,.loop l .body false,.block outer],false,false⟩,[],n⟩

theorem proceed (visit : Visits p b q ops u) (flat : ops.all (linear p) = true)
    (atStart : q.ctrl = cursor body l outer i n) :
    u.ctrl = cursor body l outer (i+ops.length) (n+ops.length) := by
  induction visit generalizing i n with
  | nil => exact atStart
  | @cons q op ops w tail s after z stack found read paid ran path ih =>
    rw [List.all_cons] at flat
    obtain ⟨plain,flat⟩ := Bool.and_eq_true_iff.mp flat
    simp only [atStart,cursor,List.cons.injEq,Raw.Cont.block.injEq] at stack
    obtain ⟨rfl,rfl⟩ := stack
    have tick : q.ctrl.ticks < b.steps := by
      simp [spent,atStart,cursor,found] at paid
      simpa [atStart,cursor] using paid
    have position : after = ⟨body,i+1⟩ := by
      simp only [Raw.machine,Raw.advance,Option.map_eq_some_iff] at found
      obtain ⟨_,_,eq⟩ := found
      exact (Prod.mk.inj eq).2.symm
    have edge : (Raw.step Raw.machine p b {} q.ctrl).state =
        cursor body l outer (i+1) (n+1) := by
      have top : q.ctrl.live.stack =
          [.block ⟨body,i⟩,.loop l .body false,.block outer] := by rw [atStart];rfl
      rw [Static.fetched' top found tick rfl,next read plain,atStart,position]
      rfl
    have endAt := ih flat edge
    simpa only [List.length_cons,show i+1+ops.length = i+(ops.length+1) by omega,
      show n+1+ops.length = n+(ops.length+1) by omega] using endAt

#print axioms next
#print axioms proceed
end Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Configured.Reply
