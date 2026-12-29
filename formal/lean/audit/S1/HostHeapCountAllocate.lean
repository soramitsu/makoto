import HostHeapCountEffect

/-! At a successful draw the primitive consumes a fresh name. Dropping
    the option retires exactly that owner. Refusal advances only the
    cursor, so both outcomes can use the same remaining count. -/
namespace Makoto.S1.HostReserve.VC.Count
open Schema Raw Full HostLive HostBox
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {h : Header} {e : Context} {r : Pool}
  {i id : Nat} {ids : List Nat} {fresh grant : Bool} {obs : Obs} {x : Machine.Choice obs}

theorem alive (grant : Bool) (id i : Nat) : (grantValue grant id i).live = true := by
  cases grant <;> simp [grantValue,boxed,num,number,Full.Value.live,Full.Value.every,filled]

theorem installed (ok : Active p f h e) (stock : r.stock = id::ids) :
    HostBox.allocate (fun _ => grant) p (attach (tested e r fresh (i+1)) (fun _ => x))
      (request h.primitive) = some (box (attach (allocated e r fresh (i+1) id grant) (fun _ => x))) := by
  let s := (tested e r fresh (i+1)).calls.live.store
  have read : readOperand s (.Copy 1) = some (num (i+1),s) := readNum rfl
  have put : Full.assign s ⟨3,[]⟩ (grantValue grant id (i+1)) =
      some (allocated e r fresh (i+1) id grant).calls.live.store :=
    writeSlot (prior := Full.empty) rfl (by simp [Full.empty,Full.Value.owners,Full.Kind.owns]) (alive ..)
  have picked : BoxOracle.select (request h.primitive) = some (3,h.primitive,.Copy 1) := rfl
  have clear : HostBox.clear (tested e r fresh (i+1)).calls (request h.primitive) = true := rfl
  have pos : (tested e r fresh (i+1)).calls.live.fid = e.fid := rfl
  simp only [HostBox.allocate,attach,pos,ok.index,picked,clear,ok.input,
    guard,ite_true,Option.bind_eq_bind,Option.bind_some,Option.pure_def]
  unfold s at read put
  simp only [BoxOracle.install,box,read,Option.bind_eq_bind,Option.bind_some]
  have order : (tested e r fresh (i+1)).stock = id::ids := stock
  rw [order]
  cases grant <;>
    simp only [grantValue,boxed,ite_true,Bool.false_eq_true,ite_false,tested,Context.state] at put <;>
    simp only [BoxOracle.draw,Heap.run,ite_true,Bool.false_eq_true,ite_false,Option.bind_some,
      free,List.nil_append,Calls.result,List.contains_nil,guard,Option.bind_eq_bind,Option.pure_def,
      tested,Context.state,put] <;>
    simp only [allocated,Pool.after,Context.state,stock,List.tail_cons,ite_true,Bool.false_eq_true,ite_false] <;> rfl

theorem requested (ok : Active p f h e) (stock : r.stock = id::ids) :
    site p (tested e r fresh (i+1)) (request h.primitive) grant x =
      .ok {data := allocated e r fresh (i+1) id grant} := by
  simp only [site,HostReserve.perform,ok.plain,Bool.false_eq_true,ite_false,
    HostBox.perform,ok.box,ite_true,installed ok stock]
  rfl

theorem discarded (ok : Active p f h e) :
    site p (allocated e r fresh i id grant) release grant x =
      .ok {data := emptied e (r.done id grant) fresh i} := by
  apply plain rfl rfl rfl _ rfl
  have op : Calls.inside f (allocated e r fresh i id grant).calls.live.store release =
      .ok {data := (emptied e (r.done id grant) fresh i).calls.live.store} := by
    cases grant <;>
      simp [release,Calls.inside,Full.perform,dropAt,Full.locate,Full.resolve,Full.get,
        Full.patch,Store.replace,allocated,emptied,Pool.done,Context.state,guard,
        grantValue,num,number,boxed,Full.Value.owners,Full.Kind.owns,Full.Value.live,
        Full.Value.every,filled,must,bind,Except.bind] <;> rfl
  unfold release at op
  simp only [Calls.perform,release,show (allocated e r fresh i id grant).calls.live.fid = e.fid from rfl,
    ok.index,must,bind,Except.bind,op]
  rfl

#print axioms alive
#print axioms installed
#print axioms requested
#print axioms discarded

end Makoto.S1.HostReserve.VC.Count
