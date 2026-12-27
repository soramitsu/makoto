import EchoPoolTail

/-! The last worker closes its socket, increments the real completion
    cell and sends the wake notification. The projected parent retains
    the worker right until it consumes the released detach call. -/
namespace Makoto.S1.HostLive.StaticFlow.Worker.Joint
open Schema Raw Full Goal Tasks Tasks.Rights
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable {ctx : Context} {a : Tail} {r u : Pool} {fd parent old : Int}
    {i : TaskId} {up : Store}

def stopped (r : Pool) (i : TaskId) : Pool :=
  {r with tasks := r.tasks.put i (some (.done 14 Full.unit))}

def plus (old : Int) := EchoCounter.update .service old

theorem returned (a : Tail) (recognized : EchoCounter.recognize (a.atomic .service) = some .service)
    (good : Good owns r) (ne : i ≠ mainId)
    (live : r.tasks.read i = some (.live 14 ⟨ctx.cells.worker fd parent,.reports []⟩))
    (count : r.cells.read ctx.cells.counterId = some ⟨.atomic,ctx.cells.counterTag,EchoCounter.word old⟩) :
    ∃ u, Reachable (service ctx a) (.running r) (.running u) ∧
      Good owns u ∧ u.tasks.read i = some (.done 14 Full.unit) ∧
      u.cells.read ctx.cells.counterId =
        some ⟨.atomic,ctx.cells.counterTag,EchoCounter.word (plus old)⟩ ∧
      (∀ j, j ≠ i → u.tasks.read j = r.tasks.read j) ∧
      (∀ j, j ≠ ctx.cells.counterId → u.cells.read j = r.cells.read j) := by
  let q := ctx.cells.worker fd parent
  let m := service ctx a
  let done := replied q 33 a.socketStatus
  let w : Node := ⟨done,.reports []⟩
  let one := r.resume i 14 w
  have close : Step m (.running r) (.running one) := by
    refine .schedule live ?_
    change Fire m r i 14 (.host (· = number a.socketStatus .I64) (fun _ => w)) _
    exact .host rfl
  have oneGood : Good owns one := good.resume live (fun _ h => h)
  have oneLive : one.tasks.read i = some (.live 14 w) := by
    simp [one,Tasks.Pool.resume,Table.put]
  let two := EchoCounter.after one i 14 ctx.cells.counterId ctx.cells.counterTag
    .service (save done (.reports [])) old
  let fetched := set done 35 (.num .u64 old)
  have increment : Step m (.running one) (.running two) := by
    refine .schedule oneLive ?_
    change Fire m one i 14 (atomic ctx a w .service) _
    rw [issued ctx a w .service recognized]
    exact (EchoCounter.transition (m := m) (r := one) rfl count).mpr rfl
  have twoGood : Good owns two := by
    have kept := oneGood.resume (dest := ⟨fetched,.reports []⟩) oneLive (fun _ h => h)
    exact kept.write (j := ctx.cells.counterId) count _
  have twoLive : two.tasks.read i = some (.live 14 ⟨fetched,.reports []⟩) :=
    EchoCounter.continued
  let waiting : Node := ⟨closed fetched,.reports []⟩
  let three := two.resume i 14 waiting
  have wake : Step m (.running two) (.running three) := by
    refine .schedule twoLive ?_
    change Fire m two i 14 (.host (· = Full.unit) (fun _ => waiting)) _
    exact .host rfl
  have threeLive : three.tasks.read i = some (.live 14 waiting) := by
    simp [three,Tasks.Pool.resume,Table.put]
  have threeGood : Good owns three := twoGood.resume twoLive (fun _ h => h)
  have endStep : Step m (.running three) (.running (stopped three i)) :=
    .schedule threeLive (.finish ne)
  refine ⟨stopped three i,.step (.step (.step (.step .refl close) increment) wake) endStep,
    threeGood.finish threeLive _,?_,?_,?_,?_⟩
  · simp [stopped,Table.put]
  · exact EchoCounter.contents (r := one) (i := i) (tag := 14) (a := .service)
      (k := save done (.reports [])) (x := old)
  · intro j away
    simp [stopped,three,two,one,EchoCounter.after,Tasks.Pool.resume,Tasks.Pool.replaceCell,
      Table.put,away]
  · intro j away
    simp [stopped,three,two,one,EchoCounter.after,Tasks.Pool.resume,Tasks.Pool.replaceCell,
      Table.put,away]

theorem detach (a : Tail) (fork : EchoParent.Fork ctx.program ctx.cells fd parent up)
    (ok : EchoDetach.check ctx.program = true) (good : Good owns r)
    (live : r.tasks.read mainId = some (.live 10 (back ctx.cells fd parent i))) :
    let q := ctx.cells.parent fd parent
    let dest := r.resume mainId 10 ⟨q,.parent⟩
    EchoDetach.run ctx.program (back ctx.cells fd parent i).snapshot = some (some i,q) ∧
    Step (service ctx a) (.running r) (.running dest) ∧
    Good owns dest ∧ (∀ k x, Holds owns dest k x → x.key ≠ .worker i) ∧
    dest.tasks.read mainId = some (.live 10 ⟨q,.parent⟩) ∧
    dest.tasks.read i = r.tasks.read i := by
  let q := ctx.cells.parent fd parent
  let args := ctx.cells.args fd parent
  let src := back ctx.cells fd parent i
  have fresh := EchoParent.fresh ctx.cells fd parent i
  have reply : EchoDetach.run ctx.program src.snapshot = some (some i,q) :=
    EchoDetach.routed ok fork.ready.2 args (some i) (by rintro j eq; cases eq; exact fresh)
  have right : owns src (.worker i 14) :=
    ((HostSpawn.returned q (EchoSpawn.request q args) (some i)).2.2.2 _).mpr
      (.inr ⟨i,rfl,rfl⟩)
  have removed : Remove owns src ⟨q,.parent⟩ (.worker i) := by
    intro x old
    refine ⟨((HostSpawn.returned q (EchoSpawn.request q args) (some i)).2.2.2 _).mpr
      (.inl old),?_⟩
    cases x with
    | cell => intro eq; cases eq
    | worker j t => intro eq; cases eq; exact fresh t old
  obtain ⟨stable,gone⟩ := good.consume (dest := ⟨q,.parent⟩) live right trivial removed
  have ne := (good.present mainId _ ⟨_,_,live,right⟩).1
  have action : (service ctx a).dispatch src = .next ⟨q,.parent⟩ := by
    change finishMain ctx a src.snapshot = _
    unfold finishMain
    rw [reply]
    rfl
  refine ⟨reply,.schedule live ?_,stable,gone,?_,?_⟩
  · rw [show back ctx.cells fd parent i = src from rfl,action]
    exact .next
  · simp [Tasks.Pool.resume,Table.put]
  · simp [Tasks.Pool.resume,Table.put,ne]

#print axioms returned
#print axioms detach
end Makoto.S1.HostLive.StaticFlow.Worker.Joint
