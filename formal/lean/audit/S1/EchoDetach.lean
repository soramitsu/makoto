import HostDetach
import EchoSpawn
import EchoAtomicCore
import Switch

/-! Echo sites 55–60. The spawn result moves through Option and Result.
    Only the successful branch can reach detach. Failure passes control
    to the socket close and counter update, outside this local step. -/
namespace Makoto.S1.EchoDetach
open HostSpawn EchoSpawn SharedCells Tasks Tasks.Rights
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def declaration (f : Schema.Func) : Bool :=
  match f.intrinsic,f.params,f.ret,f.body,f.effects with
  | some (.Sync .TaskDetach),[⟨0,.Value⟩],.Unit,none,[.Thread] =>
    f.locals.length == 1 && EchoShared.localTypes f [(0,.Task .Unit)]
  | _,_,_,_,_ => false

def check (p : Schema.Program) : Bool :=
  EchoCounter.accepts p && (p.fns[36]?).any declaration &&
  ((p.fns[10]?).any fun f => EchoShared.localTypes f
    [(36,.Task .Unit),(37,.Enum 4),(38,.Struct 3),(39,.Task .Unit)]) &&
  match p.types[3]?,p.types[4]? with
  | some (Schema.TypeDef.Struct err),some (Schema.TypeDef.Enum res) =>
    err.copy && !err.linear && err.fields.isEmpty &&
      decide (res.payloads = [[.Task .Unit],[.Struct 3]])
  | _,_ => false

def convert (s : Frame) : Option Frame := do
  let (v,t) ← operand s (.move 35)
  let success := Switch.Pattern.bind 1 [some 36]
  if Switch.acceptsPattern success v then
    let u ← Switch.install (.move 35) success v t
    (execute ⟨10,56⟩ u (.bind 37 (.variant 4 0 [.move 36]))).toOption
  else
    guard (Switch.acceptsPattern .none v)
    let u ← Switch.install (.move 35) .none v t
    let z ← (execute ⟨10,57⟩ u (.bind 38 (.record 3 []))).toOption
    (execute ⟨10,58⟩ z (.bind 37 (.variant 4 1 [.copy 38]))).toOption

def dispatch (q : Snapshot) : Option (Option TaskId × Snapshot) := do
  let s ← convert q.slots
  let (v,t) ← operand s (.move 37)
  let success := Switch.Pattern.bind 0 [some 39]
  if Switch.acceptsPattern success v then
    let u ← Switch.install (.move 37) success v t
    let (workerId,dest) ← HostDetach.consume {q with slots := u} 39
    return (some workerId,dest)
  else
    let failed := Switch.Pattern.bind 1 [none]
    guard (Switch.acceptsPattern failed v)
    let u ← Switch.install (.move 37) failed v t
    return (none,{q with slots := u})

def clear (s : Frame) : Frame :=
  fun i => if i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 39 then none else s i

def Free (q : Snapshot) :=
  q.slots 35 = none ∧ q.slots 36 = none ∧ q.slots 37 = none ∧ q.slots 39 = none ∧
  (q.slots 38 = none ∨ q.slots 38 = some (.record 3 []))

def failure (q : Snapshot) : Snapshot :=
  {q with slots := setSlot q.slots 38 (some (.record 3 []))}

variable {q : Snapshot} {a : Args} {j : TaskId} {tag : Tag} {p : Schema.Program}

private theorem vacant (free : Free q) : clear q.slots = q.slots := by
  funext i
  unfold clear
  split
  · rename_i hit
    rcases hit with rfl | rfl | rfl | rfl
    · exact free.1.symm
    · exact free.2.1.symm
    · exact free.2.2.1.symm
    · exact free.2.2.2.1.symm
  · rfl

private theorem reset {s : Frame} {i : Nat} (v : Value) (empty : s i = none) :
    setSlot (setSlot s i (some v)) i none = s := by
  funext k
  by_cases eq : k = i
  · subst k; simp [setSlot,empty]
  · simp [setSlot,eq]

theorem converted (free : Free q) (a : Args) (j : TaskId) :
    convert (reply q (request q a) (some j)).slots =
      some (setSlot q.slots 37 (some (.variant 4 0 [.task j]))) := by
  change convert (setSlot q.slots 35 (some (.optional (some (.task j))))) = _
  rw [← vacant free]
  change some (setSlot (setSlot (setSlot (setSlot (setSlot (clear q.slots) 35
    (some (.optional (some (.task j))))) 35 none) 36 (some (.task j))) 36 none)
    37 (some (.variant 4 0 [.task j]))) = _
  rw [reset _ (show clear q.slots 35 = none from rfl),reset _ (show clear q.slots 36 = none from rfl)]

theorem declined (free : Free q) (a : Args) :
    dispatch (reply q (request q a) none) = some (none,failure q) := by
  change dispatch ⟨setSlot q.slots 35 (some (.optional none)),q.grants⟩ =
    some (none,⟨setSlot q.slots 38 (some (.record 3 [])),q.grants⟩)
  rw [← vacant free]
  change some (none,Snapshot.mk (setSlot (setSlot (setSlot (setSlot
    (setSlot (clear q.slots) 35 (some (.optional none))) 35 none) 38 (some (.record 3 [])))
    37 (some (.variant 4 1 [.record 3 []]))) 37 none) q.grants) = _
  rw [reset _ (show clear q.slots 35 = none from rfl),
      reset _ (show setSlot (clear q.slots) 38 (some (.record 3 [])) 37 = none from rfl)]

def FreshId (q : Snapshot) (j : TaskId) := ∀ tag, ¬permits q (.worker j tag)

theorem launched (free : Free q) (a : Args) (unused : FreshId q j) :
    dispatch (reply q (request q a) (some j)) = some (some j,q) := by
  have erase : HostDetach.remove (SharedCells.resume q.grants 14 (some j)) j = q.grants := by
    have kept : (q.grants.workers.filter fun w => w.1 != j) = q.grants.workers := by
      apply List.filter_eq_self.mpr
      intro w mem
      exact bne_iff_ne.mpr fun eq =>
        unused w.2 (.inr ⟨w,mem,by rw [eq]⟩)
    simp [HostDetach.remove,SharedCells.resume,kept]
  unfold dispatch
  rw [converted free]
  let u := setSlot q.slots 37 (some (.variant 4 0 [.task j]))
  let s := setSlot (setSlot u 37 none) 39 (some (.task j))
  have bound : Switch.install (.move 37) (.bind 0 [some 39]) (.variant 4 0 [.task j])
      (setSlot u 37 none) = some s := by
    unfold s u
    rw [← vacant free]
    rfl
  have detach : HostDetach.consume ⟨s,SharedCells.resume q.grants 14 (some j)⟩ 39 =
      some (j,q) := by
    have restored : setSlot s 39 none = q.slots := by
      unfold s u
      rw [reset _ free.2.2.1,reset _ free.2.2.2.1]
    change (if (j == j || q.grants.workers.any fun w => w.1 == j) then
      some (j,Snapshot.mk (setSlot s 39 none)
        (HostDetach.remove (SharedCells.resume q.grants 14 (some j)) j)) else none) = _
    rw [restored,erase]
    simp
  change (Switch.install (.move 37) (.bind 0 [some 39]) (.variant 4 0 [.task j])
      (setSlot u 37 none)).bind (fun v =>
        (HostDetach.consume ⟨v,SharedCells.resume q.grants 14 (some j)⟩ 39).bind
          fun (workerId,dest) => some (some workerId,dest)) = _
  rw [bound,Option.bind_some,detach]
  rfl

def cleared (s : Frame) : Bool :=
  (s 36).isNone && (s 37).isNone && (s 39).isNone &&
  match s 38 with
  | none | some (.record 3 []) => true
  | _ => false

def run (p : Schema.Program) (q : Snapshot) : Option (Option TaskId × Snapshot) :=
  if check p && cleared q.slots then dispatch q else none

theorem routed (ok : check p = true) (free : Free q) (a : Args) (j : Option TaskId)
    (fresh : ∀ i, j = some i → FreshId q i) :
    run p (reply q (request q a) j) =
      some (j,if j.isSome then q else failure q) := by
  have vacant : cleared (reply q (request q a) j).slots = true := by
    obtain ⟨_,x,y,z,u⟩ := free
    rcases u with u | u <;> simp [cleared,reply,request,setSlot,x,y,z,u]
  rw [run,ok,vacant]
  cases j with
  | none => exact declined free a
  | some i => exact launched free a (fresh i rfl)

/-- Local scheduler projection of the successful arm. The pre-spawn
    rights exclude the fresh id. The worker may already have finished
    when the caller consumes the right. -/
theorem detached {X : Type} {after : Pool Snapshot X} (good : Good permits after)
    (live : after.tasks.read mainId = some (.live 10 (reply q (request q a) (some j))))
    (unused : FreshId q j) :
    Good permits (after.resume mainId 10 q) ∧
    (∀ i x, Holds permits (after.resume mainId 10 q) i x → x.key ≠ .worker j) ∧
    (after.resume mainId 10 q).tasks.read j = after.tasks.read j := by
  have owned : permits (reply q (request q a) (some j)) (.worker j 14) :=
    ((returned q (request q a) (some j)).2.2.2 _).mpr (.inr ⟨j,rfl,rfl⟩)
  have remove : Remove permits (reply q (request q a) (some j)) q (.worker j) := by
    intro x held
    refine ⟨((returned q (request q a) (some j)).2.2.2 _).mpr (.inl held),?_⟩
    cases x with
    | cell => intro eq; cases eq
    | worker i t =>
      intro eq
      cases eq
      exact unused t held
  obtain ⟨pool,gone⟩ := good.consume live owned trivial remove
  have ne := (good.present mainId _ ⟨_,_,live,owned⟩).1
  exact ⟨pool,gone,by simp [Pool.resume,Table.put,ne]⟩

theorem scheduled {X F : Type} [DecidableEq X] {machine : Tasks.Machine Snapshot X F}
    {r after : Pool Snapshot X} {root : Tag} {spec : Tasks.Spec Snapshot X}
    (ok : check p = true) (start : prepare p q tag = some a) (free : Free q)
    (dispatcher : machine.dispatch q = issue q (request q a))
    (good : Good permits r) (valid : r.Valid spec root)
    (live : r.tasks.read mainId = some (.live 10 q))
    (ran : Fire machine r mainId 10 (machine.dispatch q) (.running after)) :
    Step machine (.running r) (.running after) ∧
    ((after.tasks.read mainId = some (.live 10 (reply q (request q a) none)) ∧
      run p (reply q (request q a) none) = some (none,failure q) ∧
      Good permits (after.resume mainId 10 (failure q)) ∧
      (failure q).grants = q.grants ∧ after.tasks.read r.tasks.next = none) ∨
     (after.tasks.read mainId = some (.live 10 (reply q (request q a) (some r.tasks.next))) ∧
      run p (reply q (request q a) (some r.tasks.next)) = some (some r.tasks.next,q) ∧
      Good permits (after.resume mainId 10 q) ∧
      (∀ i x, Holds permits (after.resume mainId 10 q) i x → x.key ≠ .worker r.tasks.next) ∧
      (after.resume mainId 10 q).tasks.read r.tasks.next =
        some (.live 14 (HostSpawn.worker (request q a))))) := by
  obtain ⟨step,sound,_,outcomes⟩ := EchoSpawn.scheduled start dispatcher good valid live ran
  refine ⟨step,?_⟩
  rcases outcomes with ⟨parent,_,empty⟩ | ⟨parent,_,child,_⟩
  · exact .inl ⟨parent,routed ok free a none (by simp),sound.resume parent (fun _ h => h),rfl,empty⟩
  · have unused : FreshId q r.tasks.next := fun t held =>
      good.freshTask valid t mainId _ ⟨10,q,live,held⟩ rfl
    obtain ⟨pool,gone,same⟩ := detached sound parent unused
    exact .inr ⟨parent,routed ok free a _ (by rintro _ eq; cases eq; exact unused),
      pool,gone,same.trans child⟩

#print axioms declined
#print axioms launched
#print axioms routed
#print axioms detached
#print axioms scheduled
end Makoto.S1.EchoDetach
