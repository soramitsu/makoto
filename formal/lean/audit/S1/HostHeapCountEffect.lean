import HostHeapCountModel

/-! Evaluate the prelude and guard in the actual nested store. The
    arithmetic proof uses the machine width, including at the greatest
    admissible argument. -/
namespace Makoto.S1.HostReserve.VC.Count
open Schema Raw Full HostLive HostBox
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {h : Header} {e : Context} {r : Pool}
  {i : Nat} {fresh grant : Bool} {obs : Obs} {x : Machine.Choice obs}

def site (p : Schema.Program) (s : State) (op : StmtKind) (grant : Bool)
    (x : Machine.Choice obs) : X Change :=
  strip (HostReserve.perform (fun _ => grant) p (attach s (fun _ => x)) op)

theorem plain {s t : State} {op : StmtKind} {result : Option Full.Value}
    (reserve : HostReserve.marked p op = false)
    (box : HostBox.marked p op = false)
    (host : Machine.marked p op = false)
    (done : Calls.perform p s.calls op = .ok {data := t.calls,result := result})
    (same : {s with calls := t.calls} = t) :
    site p s op grant x = .ok {data := t,result := result} := by
  simp only [site,HostReserve.perform,reserve,Bool.false_eq_true,if_false,
    HostBox.perform,box,Machine.perform,host,attach,done]
  exact congrArg (fun u => Except.ok ({data := u,result := result} : Change)) same

def initial (e : Context) (r : Pool) := e.state r Full.empty Full.empty Full.empty Full.empty


theorem readNum {s : Store} {j : Nat} (here : s.locals[j]? = some (num i)) :
    readOperand s (.Copy j) = some (num i,s) := by
  simp [readOperand,load,Full.locate,here,Full.resolve,Full.get,num,number,guard,
    Full.Value.live,Full.Value.every,filled,Full.Value.owners,Full.Kind.owns]

theorem readBit {s : Store} {j : Nat} {b : Bool} (here : s.locals[j]? = some (bit b)) :
    readOperand s (.Copy j) = some (bit b,s) := by
  simp [readOperand,load,Full.locate,here,Full.resolve,Full.get,bit,guard,
    Full.Value.live,Full.Value.every,filled,Full.Value.owners,Full.Kind.owns]

theorem writeSlot {s : Store} {j : Nat} {v prior : Full.Value}
    (atSlot : s.locals[j]? = some prior) (zero : prior.owners = []) (live : v.live = true) :
    Full.assign s ⟨j,[]⟩ v = some {s with locals := s.locals.set j v,tickets := s.tickets.filter (·.dst != j)} := by
  obtain ⟨enough,eq⟩ := List.getElem?_eq_some_iff.mp atSlot
  simp [Full.assign,Full.locate,Full.resolve,Full.get,eq,live,zero,Full.patch,guard,
    Store.replace,enough]

theorem numberLive (i : Nat) : (num i).live = true := by
  simp [num,number,Full.Value.live,Full.Value.every,filled]

theorem free (i : Nat) : (num i).owners = [] := by
  simp [num,number,Full.Value.owners,Full.Kind.owns]

theorem copied (ok : Active p f h e) :
    site p (initial e r) copy grant x = .ok {data := starting e r true e.value} := by
  apply plain rfl rfl rfl _ rfl
  let s := (initial e r).calls.live.store
  have read : readOperand s (.Copy 0) = some (num e.value,s) := readNum rfl
  have put : Full.assign s ⟨1,[]⟩ (num e.value) =
      some (starting e r true e.value).calls.live.store :=
    writeSlot (prior := Full.empty) rfl (by simp [Full.empty,Full.Value.owners,Full.Kind.owns]) (numberLive _)
  unfold s at read put
  simp only [Calls.perform,copy,show (initial e r).calls.live.fid = e.fid from rfl,ok.index,
    Calls.touched,Calls.taken,Calls.moved,Calls.inside,Full.perform,compute,read,put,must,
    bind,Except.bind]
  rfl

theorem entered (ok : Active p f h e) :
    site p (starting e r true e.value) h.kind grant x =
      .ok {data := starting e r true e.value} := by
  apply plain rfl rfl rfl _ rfl
  simp only [Calls.perform,starting,Context.state,ok.index,must,bind,Except.bind]
  rfl

theorem positive (i : Nat) : Full.binary .Gt (num i) (num 0) = .ok (bit (decide (0 < i))) := by
  change Except.ok (bit (decide ((i : Int) > 0))) = _
  simp

theorem compared (ok : Active p f h e) :
    site p (starting e r fresh i) guardOp grant x = .ok {data := tested e r fresh i} := by
  apply plain rfl rfl rfl _ rfl
  let s := (starting e r fresh i).calls.live.store
  have left : readOperand s (.Copy 1) = some (num i,s) := readNum rfl
  have zero : readOperand s (.Const (.Int "0" .Usize)) = some (num 0,s) := by cbv
  have op : Calls.inside f s guardOp = .ok {data := (tested e r fresh i).calls.live.store} := by
    have free : (if fresh then Full.empty else bit true).owners = [] := by
      cases fresh <;> simp [bit,Full.empty,Full.Value.owners,Full.Kind.owns]
    have put : Full.assign s ⟨2,[]⟩ (bit (decide (0 < i))) =
        some (tested e r fresh i).calls.live.store :=
      writeSlot rfl free (by simp [bit,Full.Value.live,Full.Value.every,filled])
    simp only [guardOp,Calls.inside,Full.perform,compute,left,zero,positive,put,must,bind,
      Except.bind,pure,Except.pure]
  unfold s guardOp at op
  simp only [Calls.perform,guardOp,show (starting e r fresh i).calls.live.fid = e.fid from rfl,ok.index,
    must,bind,Except.bind,op]
  rfl

theorem branched :
    Calls.branch (tested e r fresh i).calls (.Copy 2) =
      .ok {data := (tested e r fresh i).calls,advice := {condition := decide (0 < i)}} := by
  have read : readOperand (tested e r fresh i).calls.live.store (.Copy 2) =
      some (bit (decide (0 < i)),(tested e r fresh i).calls.live.store) := readBit rfl
  simp only [Calls.branch,Full.branch,read,must,bind,Except.bind]
  rfl

theorem returned (ok : Active p f h e) :
    site p (tested e r fresh 0) leave grant x =
      .ok {data := tested e r fresh 0,result := some (num 0)} := by
  apply plain rfl rfl rfl _ rfl
  have read : readOperand (tested e r fresh 0).calls.live.store (.Copy 1) =
      some (num 0,(tested e r fresh 0).calls.live.store) := readNum rfl
  simp only [Calls.perform,leave,show (tested e r fresh 0).calls.live.fid = e.fid from rfl,
    ok.index,must,bind,Except.bind,read]
  rfl

theorem finished (ok : Active p f h e) :
    Calls.finish p (tested e r fresh 0).calls (num 0) = true := by
  simp only [Calls.finish,tested,Context.state,ok.index,ok.ret]
  cases fresh <;> simp [temp,num,number,bit,Calls.seen,Full.Value.live,Full.Value.every,filled,
    Full.empty,Full.Value.owners,Full.Kind.owns,ty,fits] <;> rfl

#print axioms plain
#print axioms copied
#print axioms entered
#print axioms positive
#print axioms compared
#print axioms branched
#print axioms returned
#print axioms finished

end Makoto.S1.HostReserve.VC.Count
