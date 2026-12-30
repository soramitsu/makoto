import HostWorkerSharedTest

/-! Execute the two possible Core return paths at the caller's
    budget. The notifying case spends exactly one more tick. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
open Schema Raw.Full Raw.Full.Goal EchoParent
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open WorkerTurn (perform runs matchesAdvice Mem Config)
set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {decl : Out}
    {x y : Int} {b : Raw.Budget} {obs : Machine.Obs}
    {z q w : Start} {body : EchoStart.Body} {sp : Span}

variable {frame sender : Func} {sites : EchoFrameCall.Spans} {inner : EchoHandoff.Inner}

variable {loc : Nat → Span} {counter : EchoCounter.Site → Stmt} {t : Store}

variable {old : Int}

def atChoice (w : Start) (body : EchoStart.Body) (loc : Nat → Span) (wake : Bool) :=
  EchoStart.cursor w.ctrl.saved 23
    [.block ⟨if wake then EchoClose.taken loc else [],0⟩,.block ⟨body.code,10⟩]

def plan (wake : Bool) : List Raw.Advice := [{},{},{condition := wake}]
def suffix (wake : Bool) : List Raw.Advice :=
  if wake then [{},{},{},{},{}] else [{},{},{},{}]

private theorem indexed (sites : EchoClose.Bundle p g loc body.code counter) (n : Nat) :
    body.code[4+n]? = (EchoClose.suffix loc)[n]? := by
  rw [← List.getElem?_drop,sites.suffixAt]

theorem reaches (sites : EchoClose.Bundle p g loc body.code counter)
    (w : Start) (wake : Bool) (room : 23 ≤ b.steps) :
    EchoStart.run p b (plan wake) (WorkerTurn.control w body) =
      some (atChoice w body loc wake) := by
  have at53 : body.code[7]? = _ := indexed sites 3
  have at54 : body.code[8]? = _ := indexed sites 4
  have at55 : body.code[9]? = _ := indexed sites 5
  cases wake <;>
    simp only [plan,WorkerTurn.control,EchoStart.run,EchoStart.cursor,Raw.step,Raw.dispatch,
      Raw.machine,Raw.advance,Option.map_some,Nat.reduceAdd,Raw.fetch,
      Bool.and_false,ite_false,Bool.false_eq_true,at53,at54,at55,
      EchoClose.suffix,List.getElem?_cons_succ,List.getElem?_cons_zero,
      Raw.plan,Raw.atom,Raw.act,Raw.moving,Raw.Config.set,EchoClose.keep,EchoClose.test,
      Nat.not_lt_of_ge (by omega : 21 ≤ b.steps),
      Nat.not_lt_of_ge (by omega : 22 ≤ b.steps),Nat.not_lt_of_ge room] <;> rfl

private theorem leaf (ok : EchoClose.unpark g = true) : g.body = none := by
  unfold EchoClose.unpark at ok
  split at ok <;> try contradiction
  simp only [Bool.and_eq_true,Option.isNone_iff_eq_none] at ok
  exact ok.1.1.1.1.2

theorem returns [Meaning] (call : Transfer p f g decl body b duo x y z q w)
    (sites : EchoClose.Bundle p g loc body.code counter) (wake : Bool)
    (room : 27 + wake.toNat ≤ b.steps) :
    ∃ a next : Raw.Frame Raw.Window, w.ctrl.saved = [a] ∧ a.fid = 14 ∧ next.fid = 14 ∧
      EchoStart.run p b (suffix wake) (atChoice w body loc wake) = some ⟨a,[],26+wake.toNat⟩ ∧
      Raw.step Raw.machine p b {} ⟨a,[],26+wake.toNat⟩ =
        ⟨.ret,.returned,⟨next,[],27+wake.toNat⟩⟩ := by
  obtain ⟨_,args,c,v,_,_,_,frame,_,last⟩ := call.carried.controls
  have saved : w.ctrl.saved = [EchoClosure.caller args c v 1] := by rw [frame]; rfl
  refine ⟨_,EchoClosure.caller args c v 2,saved,rfl,rfl,?_,?_⟩
  · obtain ⟨h,idx,ok⟩ := sites.signal
    have at57 : body.code[10]? = _ := indexed sites 6
    have at58 : body.code[11]? = _ := indexed sites 7
    have at59 : body.code[12]? = _ := indexed sites 8
    have enough : 27 ≤ b.steps := by omega
    cases wake <;>
      simp only [suffix,atChoice,saved,EchoStart.run,EchoStart.cursor,Raw.step,Raw.dispatch,
        Raw.machine,Raw.advance,Option.map_some,Nat.reduceAdd,Raw.fetch,
        Bool.and_false,ite_false,ite_true,Bool.false_eq_true,at57,at58,at59,
        List.getElem?_nil,Option.map_none,EchoClose.suffix,List.getElem?_cons_succ,
        List.getElem?_cons_zero,Raw.plan,Raw.atom,Raw.act,Raw.moving,Raw.Config.set,
        EchoClose.taken,EchoClose.notify,Raw.invoke,idx,leaf ok,Bool.toNat,
        Nat.not_lt_of_ge (by omega : 24 ≤ b.steps),
        Nat.not_lt_of_ge (by omega : 25 ≤ b.steps),
        Nat.not_lt_of_ge (by omega : 26 ≤ b.steps),Nat.not_lt_of_ge enough] <;> rfl
  · rw [show 27+wake.toNat = 26+wake.toNat+1 by omega]
    exact last _ (by omega)

#print axioms reaches
#print axioms returns
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
