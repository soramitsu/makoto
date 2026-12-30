import HostHeapRecurModel

/-! Each recursive activation receives its own option slot. A grant
    consumes one fresh name, then drops its payload before the next call.
    Refusal leaves the stock untouched while advancing the oracle. -/
namespace Makoto.S1.HostReserve.VC.Recur
open Schema Raw Full HostLive HostBox
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192

open Count (num ty resultTy Pool site readNum readBit writeSlot fitsNum numberLive free grantValue)

variable {p : Schema.Program} {f : Func} {h : Header} {ctx : Scope} {r : Pool}
  {i id t : Nat} {ids : List Nat} {grant : Bool} {obs : Obs} {x : Machine.Choice obs}

theorem installed (ok : Layout p f h) (stock : r.stock = id::ids) :
    HostBox.allocate (fun _ => grant) p (attach (tested ctx h r (i+1)) (fun _ => x))
      (request h.primitive) = some (box (attach (allocated ctx h r (i+1) id grant) (fun _ => x))) := by
  let s := (tested ctx h r (i+1)).calls.live.store
  have read : readOperand s (.Copy 0) = some (num (i+1),s) := readNum rfl
  have put : Full.assign s ⟨2,[]⟩ (grantValue grant id (i+1)) =
      some (allocated ctx h r (i+1) id grant).calls.live.store :=
    writeSlot (prior := Full.empty) rfl (by simp [Full.empty,Full.Value.owners,Full.Kind.owns]) (Count.alive ..)
  have picked : BoxOracle.select (request h.primitive) = some (2,h.primitive,.Copy 0) := rfl
  have clear : HostBox.clear (tested ctx h r (i+1)).calls (request h.primitive) = true := rfl
  have pos : (tested ctx h r (i+1)).calls.live.fid = h.fid := rfl
  simp only [HostBox.allocate,attach,pos,ok.index,picked,clear,ok.input,
    guard,ite_true,Option.bind_eq_bind,Option.bind_some,Option.pure_def]
  unfold s at read put
  simp only [BoxOracle.install,box,read,Option.bind_eq_bind,Option.bind_some]
  have order : (tested ctx h r (i+1)).stock = id::ids := stock
  rw [order]
  cases grant <;>
    simp only [grantValue,boxed,ite_true,Bool.false_eq_true,ite_false,tested,Scope.state] at put <;>
    simp only [BoxOracle.draw,Heap.run,ite_true,Bool.false_eq_true,ite_false,Option.bind_some,
      free,List.nil_append,Calls.result,List.contains_nil,guard,Option.bind_eq_bind,Option.pure_def,
      tested,Scope.state,put] <;>
    simp only [allocated,Pool.after,Scope.state,stock,List.tail_cons,ite_true,Bool.false_eq_true,ite_false] <;> rfl

theorem requested (ok : Layout p f h) (stock : r.stock = id::ids) :
    site p (tested ctx h r (i+1)) (request h.primitive) grant x =
      .ok {data := allocated ctx h r (i+1) id grant} := by
  simp only [site,HostReserve.perform,ok.plain,Bool.false_eq_true,ite_false,
    HostBox.perform,ok.box,ite_true,installed ok stock]
  rfl

theorem discarded (ok : Layout p f h) :
    site p (allocated ctx h r (i+1) id grant) release grant x =
      .ok {data := tested ctx h (r.done id grant) (i+1)} := by
  apply Count.plain rfl rfl rfl _ rfl
  have op : Calls.inside f (allocated ctx h r (i+1) id grant).calls.live.store release =
      .ok {data := (tested ctx h (r.done id grant) (i+1)).calls.live.store} := by
    cases grant <;>
      simp [release,Calls.inside,Full.perform,dropAt,Full.locate,Full.resolve,Full.get,
        Full.patch,Store.replace,allocated,tested,Pool.done,Scope.state,guard,
        grantValue,num,number,boxed,Full.Value.owners,Full.Kind.owns,Full.Value.live,
        Full.Value.every,filled,must,bind,Except.bind] <;> rfl
  unfold release at op
  simp only [Calls.perform,release,show (allocated ctx h r (i+1) id grant).calls.live.fid = h.fid from rfl,
    ok.index,must,bind,Except.bind,op]
  rfl

#print axioms installed
#print axioms requested
#print axioms discarded

end Makoto.S1.HostReserve.VC.Recur
