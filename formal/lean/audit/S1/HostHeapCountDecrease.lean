import HostHeapCountEffect

/-! A positive unsigned counter permits checked subtraction. The result
    is first written into the temporary and then assigned to the
    mutable counter. The old temporary never owns anything. -/
namespace Makoto.S1.HostReserve.VC.Count
open Schema Raw Full HostLive HostBox
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {h : Header} {e : Context} {r : Pool}
  {i : Nat} {fresh grant : Bool} {obs : Obs} {x : Machine.Choice obs}

theorem difference (ok : i < 2^64) :
    Full.binary .Sub (num (i+1)) (num 1) = .ok (num i) := by
  have bound : Fits false 64 (i : Int) := by simp [Fits]; omega
  simp [Full.binary,num,number,shifts,ordered,require,arith,Full.exact,
    Data.signed,Data.bits,bound] <;> rfl

theorem decreased (ok : Active p f h e) (bound : i < 2^64) :
    site p (emptied e r fresh (i+1)) dec grant x =
      .ok {data := computed e r i} := by
  apply plain rfl rfl rfl _ rfl
  let s := (emptied e r fresh (i+1)).calls.live.store
  have read : readOperand s (.Copy 1) = some (num (i+1),s) := readNum rfl
  have one : readOperand s (.Const (.Int "1" .Usize)) = some (num 1,s) := by cbv
  have empty : (temp fresh (i+1)).owners = [] := by
    cases fresh
    · exact free _
    · simp [temp,Full.empty,Full.Value.owners,Full.Kind.owns]
  have put : Full.assign s ⟨4,[]⟩ (num i) = some (computed e r i).calls.live.store :=
    writeSlot rfl empty (numberLive _)
  have op : Calls.inside f s dec = .ok {data := (computed e r i).calls.live.store} := by
    simp only [dec,Calls.inside,Full.perform,compute,read,one,difference bound,put,must,bind,
      Except.bind,pure,Except.pure]
  unfold s dec at op
  simp only [Calls.perform,dec,show (emptied e r fresh (i+1)).calls.live.fid = e.fid from rfl,
    ok.index,must,bind,Except.bind,op]
  rfl

theorem saved (ok : Active p f h e) :
    site p (computed e r i) save grant x =
      .ok {data := starting e r false i} := by
  apply plain rfl rfl rfl _ rfl
  let s := (computed e r i).calls.live.store
  have read : readOperand s (.Copy 4) = some (num i,s) := readNum rfl
  have put : Full.assign s ⟨1,[]⟩ (num i) = some (starting e r false i).calls.live.store :=
    writeSlot rfl (free (i+1)) (numberLive _)
  have op : Calls.inside f s save = .ok {data := (starting e r false i).calls.live.store} := by
    simp only [save,Calls.inside,Calls.write,ok.writable,read,put,must,bind,Except.bind,
      require,ite_true,pure,Except.pure]
  unfold s save at op
  simp only [Calls.perform,save,show (computed e r i).calls.live.fid = e.fid from rfl,
    ok.index,must,bind,Except.bind,op]
  rfl

#print axioms difference
#print axioms decreased
#print axioms saved

end Makoto.S1.HostReserve.VC.Count
