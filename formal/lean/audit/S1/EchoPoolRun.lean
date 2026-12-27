import EchoPoolReports

/-! Put the parent and freshly granted worker in one pool. The choice
    trace advances entry once and the new worker once for the closure
    and once per captured report. The parent is still suspended at the
    spawn return. No detach, shutdown or fair scheduling is inferred. -/
namespace Makoto.S1.HostLive.StaticFlow.Worker.Joint
open Schema Raw Full Goal Capture Tasks Tasks.Rights
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def choices (i x y : Nat) (es : List Event) : Tape :=
  (mainId,{grant := true})::(i,{})::inputs x y es

structure Result (ctx : Context) (r : Pool) (fd parent : Int) (x y : Nat) (u : Pool) : Prop where
  allowed : Selection.Allowed (machine ctx) r (choices r.tasks.next x y ctx.events)
  replay : Selection.replay (machine ctx) r (choices r.tasks.next x y ctx.events) = some u
  reached : Tasks.Reachable (machine ctx) (.running r) (.running u)
  good : Good owns u
  count : u.tasks.next = r.tasks.next + 1
  main : u.tasks.read mainId = some (.live 10 (back ctx.cells fd parent r.tasks.next))
  answer : (back ctx.cells fd parent r.tasks.next).snapshot.slots 35 =
    some (.optional (some (.task r.tasks.next)))
  exclusive : ∀ i, Holds owns u i (.worker r.tasks.next 14) ↔ i = mainId
  worker : u.tasks.read r.tasks.next = some (.live 14 ⟨ctx.cells.worker fd parent,.reports []⟩)
  stats : u.cells.read ctx.cells.mutexId = some ⟨.mutex,2,total x y ctx.events⟩
  tasks : ∀ i, i ≠ mainId → i ≠ r.tasks.next → u.tasks.read i = r.tasks.read i
  cells : ∀ j, j ≠ ctx.cells.mutexId → u.cells.read j = r.cells.read j

private theorem creditMore {rs : List Record} {n k : Nat} (h : Funded n rs) (le : n ≤ k) :
    Funded k rs := by
  induction rs generalizing n k with
  | nil => trivial
  | cons r rs ih =>
    obtain ⟨fit,limit,tail⟩ := h
    exact ⟨fit,by omega,ih tail (by omega)⟩

variable {ctx : Context} {r : Pool} {up : Store} {fd parent : Int}
    {root : Tag} {spec : Tasks.Spec Node EchoLock.V} {x y : Nat} {d : Turn.Code}

theorem run (fork : EchoParent.Fork ctx.program ctx.cells fd parent up)
    (site : Turn.Site ctx.program d) (op : ctx.op = d.stmt)
    (depth : 2 ≤ ctx.budget.depth) (steps : 26 ≤ ctx.budget.steps) (time : 26 ≤ ctx.fuel)
    (good : Good owns r) (valid : r.Valid spec root)
    (live : r.tasks.read mainId = some (.live 10 (start ctx.cells fd parent)))
    (found : r.cells.read ctx.cells.mutexId = some ⟨.mutex,2,tally x y⟩) (le : y ≤ x)
    (order : Ordered ctx.program ctx.events)
    (seen : ctx.events.all (agrees ctx.program d.stmt ctx.cells.mutexId ctx.cells.counterId
      ctx.cells.counterTag r.tasks.next) = true) :
    ∃ u, Result ctx r fd parent x y u := by
  obtain ⟨yes,pick,stable,_,main,fresh,ne,id⟩ := launch fork good valid live
  obtain ⟨entry,move,ready,active⟩ := entered (ctx := ctx) site.bridge.worker.closure stable fresh
  obtain ⟨u,allowed,trace,sound,worker,stats,count,others,cells⟩ := publish site op depth steps
    time ready active found le (creditMore order.order.funded (Nat.zero_le _)) seen
  obtain ⟨accepted,first⟩ := Selection.prepend entry move allowed trace
  obtain ⟨ok,all⟩ := Selection.prepend yes pick accepted first
  have retained : u.tasks.read mainId = some (.live 10 (back ctx.cells fd parent r.tasks.next)) := by
    rw [others mainId ne]
    simpa only [Tasks.Pool.resume,Table.put,if_neg ne] using main
  refine ⟨u,ok,all,Selection.run ok all,sound,count,retained,id,?_,worker,stats,?_,cells⟩
  · let q := ctx.cells.parent fd parent
    let req := EchoSpawn.request q (ctx.cells.args fd parent)
    have right : Holds owns u mainId (.worker r.tasks.next 14) :=
      ⟨_,_,retained,((HostSpawn.returned q req (some r.tasks.next)).2.2.2 _).mpr
        (.inr ⟨_,rfl,rfl⟩)⟩
    intro i
    exact ⟨fun claimed => sound.unique _ _ _ _ claimed right rfl trivial,fun eq => eq.symm ▸ right⟩
  · intro i other old
    rw [others i old]
    simp [launched,Rights.fork,Tasks.Pool.resume,Table.push,Table.put,old,other]

variable {p : Schema.Program} {c : EchoParent.Cells} {m : Calls.State} {obs : Machine.Obs}
    {b : Budget} {fuel : Nat}

theorem fromFork (fork : EchoParent.Fork p c fd parent up) (site : Turn.Site p d)
    (active : m.live.fid = 7) (views : m.live.views = []) (room : 0 < m.room)
    (worker : Budget) (setup : 11 ≤ worker.steps) (depth : 1 < worker.depth)
    (sendDepth : 0 < b.depth) (steps : d.bound ≤ b.steps) (enough : 10 * d.bound + 4 ≤ fuel)
    (base : Meaning) (w : IOState obs) (rest : Node → Action)
    (good : Good owns r) (valid : r.Valid spec root)
    (live : r.tasks.read mainId = some (.live 10 (start c fd parent)))
    (found : r.cells.read c.mutexId = some ⟨.mutex,2,tally x y⟩) (le : y ≤ x) :
    EchoParent.FirstRead p d.fn d.body d.span c fd parent (c.worker fd parent) m w.world w.tape worker ∧
    ∃ es last z u,
      Stream p d m fd parent base b fuel r.tasks.next 0 (EchoStart.initialized fd parent)
        w initial 0 es last z ∧ Turn.Finish p d m fd parent last z ∧ Ordered p es ∧
      es.all (agrees p d.stmt c.mutexId c.counterId c.counterTag r.tasks.next) = true ∧
      Result ⟨p,d.stmt,c,es,⟨26,2⟩,26,rest⟩ r fd parent x y u := by
  obtain ⟨read,es,last,z,stream,close,order,agreed⟩ :=
    Capture.fromFork fork site active views room worker setup depth sendDepth steps enough
      base w r.tasks.next
  obtain ⟨u,replayed⟩ := run (ctx := ⟨p,d.stmt,c,es,⟨26,2⟩,26,rest⟩)
    fork site rfl (Nat.le_refl 2) (Nat.le_refl 26) (Nat.le_refl 26) good valid live found le order agreed
  exact ⟨read,es,last,z,u,stream,close,order,agreed,replayed⟩

#print axioms run
#print axioms fromFork
end Makoto.S1.HostLive.StaticFlow.Worker.Joint
