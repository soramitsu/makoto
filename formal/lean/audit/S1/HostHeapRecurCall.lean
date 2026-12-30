import HostHeapRecurShape

/-! The actual argument operation copies the predecessor out of
    slot 3. Saving the caller consumes one unit of depth. The child has
    no retired names of its own until it executes another allocation. -/
namespace Makoto.S1.HostReserve.VC.Recur
open Schema Raw Full HostLive HostBox
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192

open Count (num ty resultTy Pool site readNum readBit writeSlot fitsNum numberLive free grantValue)

variable {p : Schema.Program} {f : Func} {h : Header} {s : Scope} {r : Pool}
  {i id t : Nat} {ids : List Nat} {grant : Bool} {obs : Obs} {x : Machine.Choice obs}

theorem passed (ok : Layout p f h) :
    Calls.lend p (Calls.elems p f) (computed s h r i).calls.live.store 0 f.params args =
      some ([num i],[],[],(computed s h r i).calls.live.store) := by
  have read : readOperand (computed s h r i).calls.live.store (.Copy 3) =
      some (num i,(computed s h r i).calls.live.store) := readNum rfl
  simp only [args,ok.params,Calls.lend,Calls.pass,read,Option.bind_eq_bind,Option.bind_some,
    Option.pure_def]
  rfl

theorem call (ok : Layout p f h) (space : 0 < s.room) :
    Calls.call p (computed s h r i).calls (some 4) h.fid args [] =
      .ok {data := (initial (s.push h r i) h (childPool r) i).calls} := by
  have room : decide (0 < (computed s h r i).calls.room) = true := decide_eq_true space
  simp only [Calls.call,ok.index,ok.sig,passed ok,room,width ok,must,bind,
    Except.bind,require,pure,Except.pure]
  rfl

theorem invoked (ok : Layout p f h) (space : 0 < s.room) :
    site p (computed s h r i) (recur h.fid) grant x =
      .ok {data := initial (s.push h r i) h (childPool r) i} := by
  apply Count.plain _ _ _ _ rfl
  · simp [HostReserve.marked,recur,ok.index,ok.ordinary]
  · simp [HostBox.marked,recur,ok.index,ok.ordinary]
  · simp [Machine.marked,recur,ok.index,ok.ordinary]
  · have normal : Calls.reach p (computed s h r i).calls (some 4) h.fid args [] =
        .ok {data := (initial (s.push h r i) h (childPool r) i).calls} := by
      simp only [Calls.reach,ok.index,must,bind,Except.bind,Calls.opOf,ok.code,
        Calls.output,Calls.readTarget,Option.isSome_some,Bool.true_or,if_true]
      exact call ok space
    simp only [Calls.perform,recur,show (computed s h r i).calls.live.fid = h.fid from rfl,
      ok.index,must,bind,Except.bind,normal]
    rfl

#print axioms passed
#print axioms call
#print axioms invoked

end Makoto.S1.HostReserve.VC.Recur
