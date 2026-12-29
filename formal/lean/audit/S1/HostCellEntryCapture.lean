import HostCellEntrySupply

/-! Start the independent replay from the actual decoded entry and
    freshly prepared arguments. The caller may vary the fuel, allocation
    cursor, oracle and all host choices outside the recorded answers. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {obs : Machine.Obs} {b : Raw.Budget}
    {a : HostBox.Request obs} {o : Heap.Oracle} {q : Node obs} {n k : Nat}
    {c : Raw.Config Raw.Window} {s : HostBox.Memory obs} {bs : List UInt8} {t : Store}

namespace Transcript

variable {rs : Machine.Tape obs} {i : Nat} {stock : List Nat}
    {stack : Raw.Spine Raw.Window} {d : HostBox.Change obs}

variable {r : Report obs}

def capture (p : Schema.Program) (a : HostBox.Request obs) : Option (Report obs) := do
  guard (decide (0 < a.budget.depth))
  let f ← p.fns[a.fid]?
  let c ← Raw.beginAt Raw.machine p a.fid
  let t ← Calls.prepare p f a.args
  scan p f a.budget a.oracle a.fuel c (HostBox.start a f t)

def adjust (a : HostBox.Request obs) (rs : Machine.Tape obs) (o : Heap.Oracle) (i k : Nat) :=
  {a with tape := rs, oracle := o, next := i, fuel := k}

theorem captured (ok : capture p a = some r) :
    Allowed obs r.log ∧ 0 < r.length ∧ r.length ≤ a.fuel ∧
    ∃ f c t, Boot p a f c t ∧
      ∀ rs, agrees rs r.log → ∀ o i k,
        let u := adjust a rs o i k
        Verdict r rs i (HostBox.start u f t).stock k (enter p u) (HostReserve.enter p u) := by
  simp only [capture,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,decide_eq_true_eq] at ok
  obtain ⟨_,depth,f,slot,c,init,t,frame,h⟩ := ok
  refine ⟨admissible h,(length h).1,(length h).2,f,c,t,⟨depth,slot,init,frame⟩,?_⟩
  intro rs same o i k
  let u := adjust a rs o i k
  have run := repeatRun h same o k i (HostBox.start u f t).stock
  have first : replace (HostBox.start a f t) rs i (HostBox.start u f t).stock =
      HostBox.start u f t := rfl
  rw [first] at run
  simp only [enter,HostReserve.enter,adjust,depth,decide_true,guard,ite_true,Option.bind_eq_bind,
    Option.pure_def,Option.bind_some,slot,init,frame,Nat.ne_of_gt depth,ite_false]
  exact run

def read (bs : List UInt8) (a : HostBox.Request obs) : Option (Schema.Program × Report obs) := do
  let p ← EchoLock.decode bs
  return (p,← capture p a)

theorem fromBytes (ok : read bs a = some (p,r)) :
    (∀ x, Raw.Represents bs x ↔ x = p) ∧
    (∀ tail, ∃ rs : Machine.Tape obs, agrees rs r.log ∧ unused rs r.log = tail) ∧
    ∃ f c t, Boot p a f c t ∧
      ∀ rs, agrees rs r.log → ∀ o i k,
        let u := adjust a rs o i k
        Verdict r rs i (HostBox.start u f t).stock k (enter p u) (HostReserve.entry bs u) := by
  simp only [read,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,
    Prod.mk.injEq] at ok
  obtain ⟨_,dec,_,seen,rfl,rfl⟩ := ok
  rw [EchoLock.decodeExact] at dec
  obtain ⟨permission,_,_,f,c,t,boot,all⟩ := captured seen
  refine ⟨Raw.uniqueAt dec,suffix permission,f,c,t,boot,?_⟩
  intro rs same o i k
  simp only [HostReserve.entry,dec]
  exact all rs same o i k

#print axioms captured
#print axioms fromBytes

end Transcript

end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry
