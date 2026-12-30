import HostProjectedLengthClause

/-! Recover the source of a word or row even if the source slot
    is empty after a move. All other writes require the frame lemma. -/
namespace Makoto.S1.HostReserve.Projected.Lengths
open Schema Raw Full HostLive HostBox Controls
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g root : Func} {s t : Store} {i j k n fid depth r : Nat}
    {op : StmtKind} {o : Schema.Operand} {c : Config Window} {stack : Spine Window}
    {obs : Machine.Obs} {a : Request obs} {m z : HostBox.Memory obs} {d : HostBox.Change obs}
    {ids : List Nat} {hint : Option Nat} {args : List Arg} {oracle : Heap.Oracle}
    {rel : Links} {x : Int}

def operand : Schema.Operand → Option Nat
  | .Copy l | .Move l => some l
  | _ => none

def change (op : StmtKind) : Origin := fun i =>
  if i ∈ Calls.whole op then (Ranges.written op).bind operand else some i

theorem sourceSlot {v : Full.Value} (got : operand o = some i)
    (read : readOperand s o = some (v,t)) : s.locals[i]? = some v := by
  cases o with
  | Const _ => contradiction
  | Copy _ => cases got; exact (copied read).2
  | Move _ =>
    cases got
    simp only [readOperand,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq,Prod.mk.injEq] at read
    obtain ⟨_,load,_,_,rfl,_⟩ := read
    letI : Goal.Meaning := ⟨fun _ _ => .unit,fun _ _ => False⟩
    exact (Goal.loadSlot load).1

theorem localBack {u : Full.Change} (ok : Calls.inside f s op = .ok u) :
    Back s u.data (change op) := by
  intro i j key old now
  unfold change at old
  split at old
  · rename_i over
    obtain ⟨o,copy,src⟩ := Option.bind_eq_some_iff.mp old
    obtain ⟨v,t,read,write⟩ := Ranges.writes ok over copy
    obtain ⟨w,found,seen⟩ := now
    rw [write] at found
    cases found
    exact ⟨_,sourceSlot src read,seen⟩
  rename_i apart
  cases old
  exact unchanged (Calls.insideStays apart ok) now

theorem ordinary (localOp : Ranges.plain op = true)
    (ok : perform oracle p m op = .ok d) :
    Back m.host.calls.live.store d.data.host.calls.live.store (change op) := by
  have raw : simple m (Calls.perform p m.host.calls op) = .ok d := by
    cases op <;> try contradiction
    all_goals exact ok
  obtain ⟨_,ran,_,eq⟩ := source raw
  rw [eq]
  cases op <;> try contradiction
  all_goals
    simp only [Calls.perform,bindOk,mustOk,reqOk,pureOk] at ran
    obtain ⟨_,_,_,_,_,inside,rfl⟩ := ran
    exact localBack inside

#print axioms sourceSlot
#print axioms localBack
#print axioms ordinary
end Makoto.S1.HostReserve.Projected.Lengths
