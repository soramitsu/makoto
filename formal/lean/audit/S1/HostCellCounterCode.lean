import HostCellCounter

/-! Recover both instructions from their actual positions in the
    decoded entry. Only facts about the incoming state and tick room
    are required. Both oracle outcomes reach site 20 after two ticks. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep
open Schema Raw.Full SharedCells
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {b : Raw.Budget} {obs : Machine.Obs} {q : Node obs}
    {i t counterTag ticks : Nat} {r : Pool obs} {m : Driver obs} {o : Heap.Oracle}
    {code : Raw.Block}

def counterCode (p : Schema.Program) : Option Raw.Block := do
  let f ← p.fns[10]?
  guard (p.entry == some 10 && EchoShared.entryTypes f && EchoShared.declarations p)
  let g ← p.fns[23]?
  let h ← p.fns[33]?
  guard (g.body.isNone && h.body.isNone && g.name.modName == "@builtin" &&
    g.name.name == "atomic_new<u64>" && decide (g.effects = [.Thread]))
  let code ← f.body
  let some (Schema.Stmt.mk (.Call (some 13) (.Fn 23) [.Value (.Const (.Int "0" .U64))] []) 18 _) := code[13]? | none
  let some (Schema.Stmt.mk (.Call (some 14) (.Fn 33) [.Value (.Move 13)] []) 19 _) := code[14]? | none
  return code

def counterAt (code : Raw.Block) (pc ticks : Nat) : Raw.Config Raw.Window :=
  ⟨⟨10,[.block ⟨code,pc⟩],false,false⟩,[],ticks⟩

def counterFrame (p : Schema.Program) (q : Node obs) :=
  q.data.host.calls.live.fid == 10 && q.data.host.calls.saved.isEmpty &&
  q.data.host.calls.live.views.isEmpty && q.data.host.calls.live.back.isEmpty &&
  (store q).tickets.isEmpty && Calls.shape p q.data.host.calls

private theorem one {dst callee site pc : Nat} {args : List Arg} {sp : Schema.Span}
    {f g : Func} {op : EchoShared.Op}
    (root : p.fns[10]? = some f)
    (decl : (p.entry == some 10 && EchoShared.entryTypes f && EchoShared.declarations p) = true)
    (idx : p.fns[callee]? = some g) (leaf : g.body = none)
    (here : code[pc]? = some ⟨.Call (some dst) (.Fn callee) args [],site,sp⟩)
    (same : EchoShared.instruction ⟨.Call (some dst) (.Fn callee) args [],site,sp⟩ = some op)
    (ready : counterFrame p q = true)
    (current : q.ctrl = counterAt code pc ticks) (room : ticks + 1 ≤ b.steps) :
    advance p b q op = some (counterAt code (pc+1) (ticks+1)) := by
  simp only [counterFrame,Bool.and_eq_true] at ready
  obtain ⟨⟨⟨⟨⟨fid,saved⟩,views⟩,back⟩,clear⟩,shape⟩ := ready
  simp only [advance,root,decl,current,counterAt,Option.bind_eq_bind,Option.bind_some]
  simp [fid,saved,views,back,clear,shape,Raw.machine,Raw.advance,here,same,
    spent,Raw.step,Raw.dispatch,Raw.fetch,Raw.locking,Raw.plan,Raw.invoke,idx,leaf,
    Raw.act,guard,show ¬b.steps ≤ ticks by omega,show ¬b.steps < ticks+1 by omega]

theorem counterReady (read : counterCode p = some code) (ready : counterFrame p q = true)
    (current : q.ctrl = counterAt code 13 ticks) (room : ticks + 2 ≤ b.steps)
    (raw : hole q 13 = true) (dst : hole q 14 = true) :
    counterPath p b q = some (counterAt code 14 (ticks+1),counterAt code 15 (ticks+2)) := by
  simp only [counterCode,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded] at read
  obtain ⟨f,root,_,decl,g,idx,h,op,_,leaf,body,_,ok⟩ := read
  split at ok <;> try contradiction
  rename_i sp first
  split at ok <;> try contradiction
  rename_i sq second
  cases ok
  simp only [Bool.and_eq_true,Option.isNone_iff_eq_none] at leaf
  have step := one (b := b) (op := .zero 18 13 23) root decl idx leaf.1.1.1.1
    first rfl ready current (by omega)
  have wrap := one (b := b) (q := {q with ctrl := counterAt code 14 (ticks+1)})
    (op := .take 19 14 33 13) (ticks := ticks+1) root decl op leaf.1.1.1.2
    second rfl ready rfl room
  simp [counterPath,raw,dst,guard,step,wrap]

/-- On sites outside the two checked instructions control is delegated
    to the surrounding dispatcher. -/
def withCounter (p : Schema.Program) (b : Raw.Budget) (o : Heap.Oracle)
    (counterTag : Nat) (m : Driver obs) : Driver obs where
  dispatch s := (counterAct p b o s counterTag).getD (m.dispatch s)
  wrap := m.wrap

theorem counterSelections {ctrl next : Raw.Config Raw.Window}
    (ok : counterPath p b q = some (ctrl,next)) (selected : r.tasks.read i = some (.live t q))
    (fresh : 0 < r.cells.next) (m : Driver obs) (o : Heap.Oracle) (counterTag : Nat) :
    let machine := withCounter p b o counterTag m
    let between := created r i t q ctrl counterTag
    Tasks.Selection.select machine r i {} = some between ∧
    Tasks.Selection.select machine between i {} =
      some (counterPool r i t o q ctrl next counterTag) := by
  obtain ⟨a,_,z⟩ := counterActions ok fresh o counterTag
  have active : (created r i t q ctrl counterTag).tasks.read i =
      some (.live t (register q ctrl r.cells.next)) := registry.2.2.1
  constructor
  · simp only [Tasks.Selection.select,withCounter,selected,a]
    rfl
  · simp only [Tasks.Selection.select,withCounter,active,z]
    rfl

theorem counterValid {ctrl next : Raw.Config Raw.Window}
    {P : Nat → Tasks.Cell Raw.Full.Value → Prop}
    (valid : r.cells.Valid P) (initial : P r.cells.next ⟨.atomic,counterTag,EchoCounter.word 0⟩) :
    r.cells.read r.cells.next = none ∧
    (counterPool r i t o q ctrl next counterTag).cells.Valid P := by
  refine ⟨?_,valid.push initial⟩
  cases hit : r.cells.read r.cells.next with
  | none => rfl
  | some c => exact absurd (valid.2 _ _ hit).1.2 (Nat.lt_irrefl _)

theorem fromCode (read : counterCode p = some code) (ready : counterFrame p q = true)
    (current : q.ctrl = counterAt code 13 ticks) (room : ticks + 2 ≤ b.steps)
    (raw : hole q 13 = true) (dst : hole q 14 = true) (safe : Separate q)
    (selected : r.tasks.read i = some (.live t q))
    (valid : r.cells.Valid (fun _ _ => True))
    (m : Driver obs) (o : Heap.Oracle) (counterTag : Nat) :
    let mid := counterAt code 14 (ticks+1)
    let last := counterAt code 15 (ticks+2)
    let machine := withCounter p b o counterTag m
    let dest := counterPool r i t o q mid last counterTag
    let after := counterResult o q mid last r.cells.next counterTag
    Tasks.Reachable machine (.running r) (.running dest) ∧
    r.cells.read r.cells.next = none ∧ dest.cells.Valid (fun _ _ => True) ∧
    Separate after ∧ dest.tasks.read i = some (.live t after) ∧
    dest.cells.read r.cells.next = some ⟨.atomic,counterTag,EchoCounter.word 0⟩ ∧
    after.ctrl = last ∧ after.data.host = q.data.host ∧ after.data.stock = q.data.stock ∧
    after.data.next = q.data.next + 1 ∧ after.aux 12 = q.aux 12 ∧ after.aux 13 = none ∧
    after.aux 14 = some (.optional (if o q.data.next then some (.shared (.atomic r.cells.next)) else none)) := by
  have path := counterReady read ready current room raw dst
  have fresh := valid.1
  obtain ⟨one,_,two⟩ := counterActions path fresh o counterTag
  have reach := (counterSteps (m := withCounter p b o counterTag m)
    (o := o) (counterTag := counterTag) path selected fresh
    (by simp [withCounter,one]) (by simp [withCounter,two])).2.2
  obtain ⟨_,separate,state,host,stock,cursor,gone,wrapper,keep,_⟩ :=
    counterSlots path safe o r.cells.next counterTag
  obtain ⟨unused,good⟩ := counterValid (q := q) (i := i) (t := t) (o := o) (counterTag := counterTag)
    (ctrl := counterAt code 14 (ticks+1)) (next := counterAt code 15 (ticks+2)) valid trivial
  exact ⟨reach,unused,good,separate,counterCells.1,counterCells.2.2.1,state,host,stock,cursor,
    keep 12 (by decide) (by decide),gone,wrapper⟩

#print axioms counterReady
#print axioms fromCode
end Makoto.S1.HostLive.StaticFlow.CellStep
