import HostProjectedLengthLend

/-! Retiring and replacing the reserved backing store does not
    affect any enclosing row's length. The new Boolean result supplies
    neither a size nor a word. -/
namespace Makoto.S1.HostReserve.Projected.Lengths
open Schema Raw Full HostLive HostBox Controls
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g root : Func} {s t : Store} {i j k n fid depth r : Nat}
    {op : StmtKind} {o : Schema.Operand} {c : Config Window} {stack : Spine Window}
    {obs : Machine.Obs} {a : Request obs} {m z : HostBox.Memory obs} {d : HostBox.Change obs}
    {ids : List Nat} {hint : Option Nat} {args : List Arg} {oracle : Heap.Oracle}
    {rel : Links} {x : Int}

variable {plan : Plan} {input : Input} {decision : Decision} {fresh : Nat}
    {v : Full.Value} {key : Observation}

theorem patched (access : Access s plan input)
    (write : patch input.path input.container (input.after plan decision fresh) = some v)
    (new : shows v key) : At s.locals plan.target.localId key := by
  obtain ⟨old,get⟩ := atPlace access.found
  refine ⟨_,old,?_⟩
  by_cases empty : input.path = []
  · rw [empty,noPath] at get
    rw [Option.some.inj get]
    rw [empty,patch] at write
    cases write
    cases key with
    | word x =>
      change .node (.vec _ _) _ = number x .Usize at new
      cases new
    | size n => exact ⟨rfl,new.2⟩
  obtain ⟨kind,len⟩ := Calls.topSame write empty
  exact shape kind len new

theorem afterWrite (access : Access s plan input)
    (write : Wrote s t plan input decision fresh) : Back s t some := by
  intro i j key eq now
  cases eq
  obtain ⟨v,atSlot,seen⟩ := now
  by_cases dst : i = plan.dst
  · rw [dst,write.slots.1] at atSlot
    cases atSlot
    cases key with
    | word x =>
      change bit decision.ok = number x .Usize at seen
      cases seen
    | size n => exact nomatch seen.1
  by_cases root : i = plan.target.localId
  · obtain ⟨w,a,b,patching,put,out,rfl⟩ := write
    have hit : b.locals[i]? = some v := atSlot
    rw [Static.slotNe out dst,root,Static.slotEq put] at hit
    cases hit
    rw [root]
    exact patched access patching seen
  exact ⟨v,(write.slots.2.1 i dst root).symm.trans atSlot,seen⟩

theorem booked (ok : perform oracle p m op = .ok d)
    (marked : HostReserve.marked p op = true) (projected : extra op = true) :
    Back m.host.calls.live.store d.data.host.calls.live.store some := by
  rcases casesOf ok with old | ⟨r,x,id,ids,t,prep,_,write,rfl⟩
  · rw [prior marked projected] at old
    contradiction
  exact afterWrite (prepared prep).2.2 write

#print axioms patched
#print axioms afterWrite
#print axioms booked
end Makoto.S1.HostReserve.Projected.Lengths
