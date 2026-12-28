import DataCallRun

/-! Replay a root invocation as a subcall. The bottom activation
    receives the caller's result destination. Every activation above
    it retains its existing destination and loan targets. -/
namespace Makoto.S1.Raw.Full.Calls.Nest
open Schema
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000

structure Parent where
  caller : Act
  saved : List Act
  dst : Option Nat

def bindAct (up : Parent) (a : Act) (rest : List Act) : Act :=
  {a with dst := if rest.isEmpty then up.dst else a.dst}

def extend (up : Parent) : List Act → List Act
  | [] => up.caller::up.saved
  | x::xs => bindAct up x xs :: extend up xs

def join (up : Parent) (s : State) : State :=
  {s with live := bindAct up s.live s.saved, saved := extend up s.saved}

def change (up : Parent) (d : Change) : Change := {d with data := join up d.data}

variable {p : Schema.Program} {s : State} {d : Change} {v : Value} {t : Store}
  {dst : Option Nat} {i : Nat} {args : List Arg} {ghosts : List Spec}
  {g : Func} {op : HeapOp} (up : Parent)

theorem answerMore (ran : answer p s t v = .ok d) (more : s.saved ≠ []) :
    d.result = none ∧ answer p (join up s) t v = .ok (change up d) := by
  obtain ⟨a,input,xs,room⟩ := s
  cases xs with
  | nil => exact (more rfl).elim
  | cons caller rest =>
    simp only [answer,bindOk,mustOk,reqOk,pureOk,Prod.exists] at ran
    obtain ⟨g,index,outs,r,loans,_,valid,w,done,rfl⟩ := ran
    refine ⟨rfl,?_⟩
    simp only [join,extend,answer,bindOk,mustOk,reqOk,pureOk,Prod.exists]
    exact ⟨g,index,outs,r,loans,(),valid,w,done,rfl⟩

theorem serving (ran : serve p s op g dst i args ghosts = .ok d) :
    d.result = none ∧ serve p (join up s) op g dst i args ghosts = .ok (change up d) := by
  simp only [serve,bindOk,mustOk,reqOk,pureOk,Prod.exists] at ran
  obtain ⟨_,framed,vs,looks,back,t,given,_,steady,ws,dead,v,opOk,_,seen,e,done,rfl⟩ := ran
  obtain ⟨none,replay⟩ := answerMore up done (by simp)
  refine ⟨none,?_⟩
  simp only [serve,bindOk,mustOk,reqOk,pureOk,Prod.exists]
  exact ⟨(),framed,vs,looks,back,t,given,(),steady,ws,dead,v,opOk,(),seen,change up e,replay,rfl⟩

theorem calling (ran : call p s dst i args ghosts = .ok d) :
    d.result = none ∧ call p (join up s) dst i args ghosts = .ok (change up d) := by
  simp only [call,bindOk,mustOk,reqOk,pureOk,Prod.exists] at ran
  obtain ⟨g,fn,_,sig,vs,looks,back,t,given,_,steady,_,room,rfl⟩ := ran
  refine ⟨rfl,?_⟩
  simp only [call,bindOk,mustOk,reqOk,pureOk,Prod.exists]
  exact ⟨g,fn,(),sig,vs,looks,back,t,given,(),steady,(),room,rfl⟩

theorem reaching (ran : reach p s dst i args ghosts = .ok d) :
    d.result = none ∧ reach p (join up s) dst i args ghosts = .ok (change up d) := by
  simp only [reach,bindOk,mustOk] at ran ⊢
  obtain ⟨f,fn,did⟩ := ran
  rw [← exists_and_left]
  refine ⟨f,?_⟩
  rw [and_left_comm]
  refine ⟨fn,?_⟩
  cases o : opOf f with
  | some op => rw [o] at did; exact serving up did
  | none =>
    rw [o] at did
    cases out : output f dst args ghosts with
    | some print =>
      rw [out] at did
      change emit s print = .ok d at did
      unfold emit at did
      split at did <;> try contradiction
      rename_i valid
      cases did
      exact ⟨rfl,show emit (join up s) print = _ from if_pos valid⟩
    | none =>
      rw [out] at did
      cases read : readTarget f dst args ghosts with
      | false => simp only [read,Bool.false_eq_true,ite_false] at did ⊢;exact calling up did
      | true =>
        simp only [read,ite_true,receive,bindOk,mustOk,pureOk] at did ⊢
        obtain ⟨a,here,rfl⟩ := did
        exact ⟨rfl,a,here,rfl⟩

end Makoto.S1.Raw.Full.Calls.Nest
