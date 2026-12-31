import HostFlowDynamicVecStep

/-! The returned value comes from the tracked slot. The final read
    uses the real move operand in the bottom activation. -/
namespace Makoto.S1.HostReserve.StaticVec.Elements
open Schema Raw Full HostLive HostBox
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def last (root : Option Nat) : StmtKind → Bool
  | .Return (some (.Move j)) => decide (root = some j)
  | _ => false

theorem finalSlot {root : Option Nat} {op : StmtKind} (h : last root op = true) :
    ∃ j, root = some j ∧ op = .Return (some (.Move j)) := by
  unfold last at h
  split at h <;> try contradiction
  exact ⟨_,of_decide_eq_true h,rfl⟩

def scan (p : Schema.Program) (f : Func) (st : Static.St) (root : Option Nat) : Block → Bool
  | [] => false
  | stmt :: rest =>
    if rest.isEmpty then
      last root stmt.kind && (StaticBox.Series.finish p f st stmt.kind).isSome
    else transfers stmt.kind && (Line.edge p f st root stmt.kind).any fun (u,j) =>
      scan p f u (some j) rest

theorem readBack {obs : Machine.Obs} {p : Schema.Program} {f : Func} {st : Static.St}
    {o : Static.Out} {q : Calls.State} {j : Nat} {t : Store} {v : Full.Value}
    {w : Effects.World} {rs : Machine.Tape obs}
    (live : StaticSite.Frame p f (Calls.viewsOf f) st q)
    (prior : Held q.live.store (some j)) (bottom : q.saved = [])
    (quiet : Calls.gentle f (.Return (some (.Move j))) = true)
    (leave : StaticFlow.action p f (fun _ => false) (.Return (some (.Move j))) st = some o)
    (ret : Machine.perform p ⟨q,w,rs⟩ (.Return (some (.Move j))) =
      .ok {data := ⟨Machine.put q t,w,rs⟩,result := some v}) : OnlyStorage v := by
  have safe : ((Calls.touched (.Return (some (.Move j)))).all fun l => !q.live.views.contains l) = true := by
    rw [live.shared]
    exact (Bool.and_eq_true_iff.mp quiet).1
  simp only [StaticFlow.action,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,Prod.exists] at leave
  obtain ⟨_,_,got,_,_,_⟩ := leave
  obtain ⟨z,r,read,_,_⟩ := Static.operandOk live.model got
  have answer : Calls.perform p q (.Return (some (.Move j))) = Calls.answer p q r z := by
    simp only [Calls.perform,live.active,must,safe,require,if_true,read]
    rfl
  have event : Machine.perform p ⟨q,w,rs⟩ (.Return (some (.Move j))) =
      .ok {data := ⟨Machine.put q r,w,rs⟩,result := some z} := by
    simp only [Machine.perform,Machine.marked,Bool.false_eq_true,ite_false,answer,Calls.answer,Machine.put,bottom]
    rfl
  have eq : z = v := Option.some.inj (congrArg (·.result) (Except.ok.inj (event.symm.trans ret)))
  obtain ⟨_,slot,empty⟩ := (prior j rfl).2
  simp only [readOperand,load,locate,resolve,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at read
  obtain ⟨_,⟨_,⟨x,hit,_,rfl,_,get,rfl⟩,_,_,rfl⟩,_,_,rfl,_⟩ := read
  cases get
  rw [← eq,← Option.some.inj (slot.symm.trans hit)]
  exact empty

#print axioms readBack
end Makoto.S1.HostReserve.StaticVec.Elements
