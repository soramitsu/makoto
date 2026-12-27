import EchoSpawn
import EchoClosure

/-! Recover the raw spawn instruction from the checked launch window.
    Connect the scheduler's success branch to the checked service entry.
    A refusal and a successful allocation both consume a caller tick. -/
namespace Makoto.S1.EchoSpawn
open HostLive HostSpawn EchoShared Tasks Tasks.Rights
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

private theorem mapped {α β : Type} {xs : List α} {fn : α → Option β} {ys : List β}
    {i : Nat} {y : β} (ok : xs.mapM fn = some ys) (atY : ys[i]? = some y) :
    ∃ x, xs[i]? = some x ∧ fn x = some y := by
  induction xs generalizing ys i with
  | nil =>
    have h : ys = [] := by simpa [eq_comm] using ok
    simp [h] at atY
  | cons x xs ih =>
    simp only [List.mapM_cons,bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at ok
    obtain ⟨z,head,zs,rest,rfl⟩ := ok
    cases i with
    | zero =>
      have h : z = y := Option.some.inj atY
      exact ⟨x,rfl,h ▸ head⟩
    | succ i => exact ih rest atY

def command (sp : Schema.Span) : Schema.Stmt :=
  ⟨.Spawn 35 14 [.Copy 27,.Move 32,.Move 34,.Copy 21],54,sp⟩

private theorem decoded {s : Schema.Stmt}
    (ok : EchoShared.instruction s = some (.spawn 54 35 14 27 32 34 21)) :
    ∃ sp, s = command sp := by
  unfold EchoShared.instruction at ok
  split at ok <;> try contradiction
  all_goals simp only [bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at ok
  all_goals try contradiction
  case h_3 => obtain ⟨_,_,_,_,h⟩ := ok; contradiction
  case h_6 => cases ok; exact ⟨_,rfl⟩

variable {p : Schema.Program} {q : Snapshot} {tag : Tag} {a : Args}

def Located (p : Schema.Program) (body : Raw.Block) : Prop :=
  ∃ f code loop h c inv dec flag sp,
    p.fns[10]? = some f ∧ f.body = some code ∧ code[21]? = some loop ∧
    loop.kind = .While h c inv dec body flag ∧ body[14]? = some (command sp)

theorem located (ok : prepare p q tag = some a) : ∃ body, Located p body := by
  have atSite := of_decide_eq_true (Bool.and_eq_true_iff.mp (checked.mp ok).1).2
  simp only [extract,bind,Option.bind_eq_some_iff] at atSite
  obtain ⟨_,_,f,atFn,_,_,code,atCode,loop,found,rest⟩ := atSite
  split at rest <;> try contradiction
  rename_i h c inv dec body flag kind
  simp only [Option.bind_eq_some_iff,pure,Option.some.injEq,Prod.mk.injEq] at rest
  obtain ⟨_,_,_,read,_,rfl⟩ := rest
  obtain ⟨s,pos,op⟩ := mapped (i := 4) (y := .spawn 54 35 14 27 32 34 21) read rfl
  obtain ⟨sp,rfl⟩ := decoded op
  rw [List.getElem?_take,if_pos (by decide),List.getElem?_drop] at pos
  exact ⟨body,f,code,loop,h,c,inv,dec,flag,sp,atFn,atCode,found,kind,pos⟩

def caller (body : Raw.Block) (k : Raw.Spine Raw.Window)
    (saved : List (Raw.Frame Raw.Window)) (pc ticks : Nat) : Raw.Config Raw.Window :=
  ⟨⟨10,.block ⟨body,pc⟩ :: k,false,false⟩,saved,ticks⟩

theorem callerStep {body : Raw.Block} (pos : Located p body)
    (k : Raw.Spine Raw.Window) (saved : List (Raw.Frame Raw.Window))
    (b : Raw.Budget) (ticks : Nat) (room : ticks < b.steps) (switches : Bool) :
    Raw.step Raw.machine p b {switches} (caller body k saved 14 ticks) =
      ⟨if switches then .yield else .next,if switches then .switched else .running,
       caller body k saved 15 (ticks+1)⟩ := by
  obtain ⟨_,_,_,_,_,_,_,_,sp,_,_,_,_,atSite⟩ := pos
  have fetch : Raw.machine.fetch ⟨body,14⟩ = some (command sp,⟨body,15⟩) := by
    change Raw.advance _ = _
    simp [Raw.advance,atSite]
  cases switches <;>
    simp only [caller,Raw.step,Raw.dispatch,fetch,Raw.fetch,command,Raw.locking,
      Bool.false_and,Bool.false_eq_true,ite_false,show ¬ticks+1 > b.steps by omega,
      Raw.plan,Raw.act,ite_true]

/-- The caller and worker use different stacks. The pool selects when the
    granted task is dispatched. Its first Core transition enters the
    service with the exact payload and the two registered cell handles. -/
theorem handoff {X F : Type} [DecidableEq X] {machine : Tasks.Machine Snapshot X F}
    {r after : Tasks.Pool Snapshot X} {root : Tag} {spec : Tasks.Spec Snapshot X}
    (ok : prepare p q tag = some a) (workerOk : EchoClosure.check p = true)
    (dispatcher : machine.dispatch q = issue q (request q a))
    (good : Good permits r) (valid : r.Valid spec root)
    (live : r.tasks.read mainId = some (.live 10 q))
    (ran : Fire machine r mainId 10 (machine.dispatch q) (.running after))
    (b : Raw.Budget) (room : 1 ≤ b.steps) (depth : 1 < b.depth) :
    Good permits after ∧
    ((after.tasks.next = r.tasks.next ∧ after.tasks.read r.tasks.next = none ∧
      ∃ back, after.tasks.read mainId = some (.live 10 back) ∧
        back.slots 35 = some (.optional none) ∧ intact back a ∧
        ∀ x, permits back x ↔ permits q x) ∨
     ((∀ k, Holds permits after k (.worker r.tasks.next 14) ↔ k = mainId) ∧
      ∃ back task f g args x y body,
        after.tasks.read mainId = some (.live 10 back) ∧
        back.slots 35 = some (.optional (some (.task r.tasks.next))) ∧ intact back a ∧
        after.tasks.read r.tasks.next = some (.live 14 task) ∧
        task.grants = bundle (EchoShared.worker a.mu a.count) [] ∧
        p.fns[14]? = some f ∧ p.fns[7]? = some g ∧
        f.body = some (EchoClosure.callBody args x y) ∧ g.body = some body ∧
        Closure.relay task.slots args =
          some (child a.mu a.count a.socket a.limit,EchoClosure.residue a.socket a.limit) ∧
        Raw.beginAt Raw.machine p 14 = some ⟨EchoClosure.caller args x y 0,[],0⟩ ∧
        Raw.step Raw.machine p b {} ⟨EchoClosure.caller args x y 0,[],0⟩ =
          ⟨.call,.running,⟨Raw.start Raw.machine 7 body,[EchoClosure.caller args x y 1],1⟩⟩ ∧
        FixedSlots.Active p g (EchoClosure.handles a.mu a.count) (Raw.start Raw.machine 7 body).stack)) := by
  obtain ⟨_,sound,_,cases⟩ := scheduled ok dispatcher good valid live ran
  refine ⟨sound,?_⟩
  rcases cases with ⟨back,unchanged,empty⟩ | ⟨back,_,entry,owned⟩
  · obtain ⟨kept,value,_,perms⟩ := resumed ok none
    exact .inl ⟨unchanged,empty,_,back,value,kept,by simpa using perms⟩
  · obtain ⟨kept,value,_,_⟩ := resumed ok (some r.tasks.next)
    obtain ⟨f,g,args,x,y,body,src,dst,code,found,send,initial,call,active,_⟩ :=
      EchoClosure.start (m := a.mu) (a := a.count) workerOk rfl rfl a.socket a.limit b room depth
    exact .inr ⟨owned,_,_,f,g,args,x,y,body,back,value,kept,entry,rfl,
      src,dst,code,found,send,initial,call,active⟩

#print axioms located
#print axioms callerStep
#print axioms handoff
end Makoto.S1.EchoSpawn
