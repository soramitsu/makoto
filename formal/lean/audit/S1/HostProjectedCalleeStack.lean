import HostProjectedCalleeRestore

/-! A suspended caller retains exactly the facts outside the
    argument footprint. On resumption the destination is written after
    all exclusive loans, just as in the call interpreter. -/
namespace Makoto.S1.HostReserve.Projected.Callee
open Schema Raw Full HostLive HostBox Controls
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g root : Func} {s t u : Store} {i j k n fid depth r : Nat}
    {op : StmtKind} {o : Schema.Operand} {q : Schema.Place} {c : Config Window}
    {obs : Machine.Obs} {a : Request obs} {m z : HostBox.Memory obs} {d : HostBox.Change obs}
    {ids : List Nat} {hint : Option Nat} {args : List Full.Value} {oracle : Heap.Oracle}
    {v w : Full.Value} {env nextEnv : Lengths.Origin} {stack : Spine Window}

structure Waiting where
  prior : Lengths.Origin
  back : Calls.Targets
  dst : Option Nat

structure Stack where
  active : Lengths.Origin
  saved : List Waiting

def History (args : List Full.Value) :
    List Waiting → Calls.Targets → Option Nat → List Calls.Act → Prop
  | [],_,_,_ => True
  | h::hs,back,dst,up::tail => back = h.back ∧ dst = h.dst ∧
      Post.Valid args up.store h.prior ∧ History args hs up.back up.dst tail
  | _::_,_,_,[] => False

def Valid (args : List Full.Value) (state : Calls.State) (st : Stack) :=
  Post.Valid args state.live.store st.active ∧
  History args st.saved state.live.back state.live.dst state.saved

def clear : Stack := ⟨Lengths.clear,[]⟩

theorem erased (args : List Full.Value) (state : Calls.State) : Valid args state clear :=
  ⟨(fun _ _ no => nomatch no),by simp [clear,History]⟩

def resultAt (env : Lengths.Origin) (dst to : Option Nat) : Lengths.Origin :=
  match dst with
  | none => env
  | some l => set env l to

variable {to dst : Option Nat}

theorem result (prior : Post.Valid args s env) (fact : Names args to v)
    (ok : Calls.result ids s v dst = some t) : Post.Valid args t (resultAt env dst to) := by
  cases dst with
  | none =>
    simp only [Calls.result,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at ok
    obtain ⟨_,_,rfl⟩ := ok
    exact prior
  | some l =>
    simp only [Calls.result,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,put⟩ := ok
    exact update prior (fun _ ne => Calls.assignSame ne put)
      (fun j known => (assigned put).trans (congrArg some (fact j known)))

variable {up : Calls.Act} {live : Calls.State} {out : Calls.Change} {h : Waiting}
    {hs : List Waiting} {tail : List Calls.Act}

theorem answer (suspended : live.saved = up::tail)
    (prior : History args (h::hs) live.live.back live.live.dst (up::tail))
    (held : Post.Valid args s env) (fact : Names args to v)
    (ok : Calls.answer p live s v = .ok out) :
    Valid args out.data ⟨resultAt (restore h.prior env h.back) h.dst to,hs⟩ := by
  simp only [Calls.answer,suspended,bindOk,mustOk,reqOk,Prod.exists,pureOk] at ok
  obtain ⟨_,_,_,_,read,_,_,_,resume,rfl⟩ := ok
  simp only [Calls.resume,Option.bind_eq_bind,Option.bind_eq_some_iff] at resume
  obtain ⟨_,write,last⟩ := resume
  obtain ⟨back,dest,parent,older⟩ := prior
  rw [back] at read
  rw [dest] at last
  have ready := result (returned parent held read write) fact last
  exact ⟨ready,older⟩

#print axioms erased
#print axioms result
#print axioms answer
end Makoto.S1.HostReserve.Projected.Callee
