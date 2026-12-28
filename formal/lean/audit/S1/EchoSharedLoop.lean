import EchoSharedPool

/-! Cover the statements between setup and launch, between launches
    and up to the final drops. Branches and switch arms are all
    visited. The result is independent of how often a loop executes. -/
namespace Makoto.S1.EchoShared
open Schema SharedCells
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

open Raw.Full

def allowed (p : Schema.Program) (i : Nat) : Bool :=
  match i,p.fns[i]?.bind (·.intrinsic) with
  | 21,some (.Sync .AtomicFetchAddWrap) | 22,some (.Sync .AtomicLoad)
  | 25,some (.Host .Accept) | 28,some (.Host .NetClose)
  | 35,some (.Sync .TaskCurrent) | 36,some (.Sync .TaskDetach)
  | 37,some (.Sync .TaskPark) => true
  | _,_ => false

def children (p : Schema.Program) : StmtKind → Option Raw.Block
  | .If _ l r => some (l ++ r)
  | .Switch _ arms => some (arms.flatMap (·.body))
  | .While [] (.Const (.Bool true)) _ _ body _ => some body
  | .Call _ (.Fn i) _ [] => if allowed p i then some [] else none
  | .Let .. | .Assign .. | .Break 0 | .Continue 0 => some []
  | _ => none

def flatten (p : Schema.Program) : Nat → Raw.Block → Option Raw.Block
  | _,[] => some []
  | 0,_::_ => none
  | n+1,stmt::tail => do
    let more ← children p stmt.kind
    return stmt :: (← flatten p n (more ++ tail))

def gaps (p : Schema.Program) : Option Raw.Block := do
  let f ← p.fns[10]?
  let code ← f.body
  let [loop,close,bind,wait,⟨.Drop ⟨17,[]⟩,74,_⟩,⟨.Drop ⟨12,[]⟩,75,_⟩,
       ⟨.Return (some (.Const (.Int "0" .U8))),76,_⟩] := code.drop 21 | none
  let .While [] (.Const (.Bool true)) _ _ body _ := loop.kind | none
  let before := (code.drop 17).take 4
  flatten p 128 (before ++ body.take 10 ++ body.drop 15 ++ [close,bind,wait])

def avoids (stmt : Stmt) : Bool :=
  let touched := Calls.touched stmt.kind
  !touched.contains 12 && !touched.contains 17

def safe (p : Schema.Program) := check p && (gaps p).any (·.all avoids)

variable {p : Schema.Program} {xs : Raw.Block} {stmt : Stmt} {m a : Handle}

theorem outside (ok : safe p = true) (read : gaps p = some xs) (atSite : stmt ∈ xs) :
    12 ∉ Calls.touched stmt.kind ∧ 17 ∉ Calls.touched stmt.kind := by
  simp only [safe,read,Option.any_some,Bool.and_eq_true,List.all_eq_true] at ok
  simpa [avoids] using ok.2 stmt atSite

theorem ordinary {f : Func} {s : Store} {d : Raw.Full.Change}
    (ok : safe p = true) (read : gaps p = some xs) (atSite : stmt ∈ xs)
    (ran : Calls.inside f s stmt.kind = .ok d) :
    Calls.Same 12 s d.data ∧ Calls.Same 17 s d.data := by
  obtain ⟨one,two⟩ := outside ok read atSite
  exact ⟨Calls.insideSame one ran,Calls.insideSame two ran⟩

/-- Model arbitrary writes confined to the footprint, including a
    skipped or repeated instruction. The relation makes no assumption
    about the new contents of any slot inside the footprint. -/
def Frame (k : StmtKind) (s t : Slots) :=
  ∀ j, j ∉ Calls.touched k → get t j = get s j

def keeps (m a : Handle) (s : Slots) :=
  get s 12 = some (some m) ∧ get s 17 = some (some a)

def project (s : Slots) : Option Slots := do
  let some m ← get s 12 | none
  let some a ← get s 17 | none
  return parent m a

inductive Visits (xs : Raw.Block) (ops : List Op) (o : Heap.Oracle) (m a : Handle) (n : Nat) :
    List Slots → Slots → Prop where
  | start : Visits xs ops o m a n [] (parent m a)
  | other {s t launches stmt} : Visits xs ops o m a n launches s →
      stmt ∈ xs → Frame stmt.kind s t → Visits xs ops o m a n launches t
  | spawn {s u t child launches} : Visits xs ops o m a n launches s →
      project s = some u → run o m a ops n u = some (n,.worker 14 35 t child) →
      Visits xs ops o m a n (child::launches) t

theorem retained {t : Slots} {initial ops : List Op} {o : Heap.Oracle} {n : Nat}
    {launches : List Slots} (ok : safe p = true) (read : gaps p = some xs)
    (code : extract p = some (initial,ops)) (seen : Visits xs ops o m a n launches t) :
    keeps m a t ∧ ∀ child ∈ launches, child = worker m a := by
  induction seen with
  | start => exact ⟨⟨rfl,rfl⟩,by simp⟩
  | other _ site change ih =>
    obtain ⟨one,two⟩ := outside ok read site
    exact ⟨⟨(change _ one).trans ih.1.1,(change _ two).trans ih.1.2⟩,ih.2⟩
  | spawn _ ready ran ih =>
    simp only [project,ih.1.1,ih.1.2,Option.bind_eq_bind,Option.bind_some,Option.pure_def,
      Option.some.injEq] at ready
    subst_vars
    rw [(windows (Bool.and_eq_true_iff.mp ok).1 code o n m a).2] at ran
    cases ran
    refine ⟨⟨rfl,rfl⟩,?_⟩
    simpa using ih.2

def cleanup (s : Slots) : Option Slots := do
  let refs ← project s
  return remove (remove refs 17) 12

theorem released {s : Slots} (held : keeps m a s) : cleanup s = some [] := by
  simp [cleanup,project,held.1,held.2,parent,remove]

def verifyLoop (bs : List UInt8) := (EchoLock.decode bs).any fun p =>
  safe p && (EchoLock.locate p).any fun pair => EchoLock.site pair.1

theorem loopFromBytes {bs : List UInt8} (ok : verifyLoop bs = true) :
    ∃ p xs initial ops, (∀ q, Raw.Represents bs q ↔ q = p) ∧
      verifyLock bs = true ∧ gaps p = some xs ∧ extract p = some (initial,ops) ∧
      ∀ (o : Heap.Oracle) (n : Nat) (m a : Handle),
        run o m a initial n [] = some (outcome o n m a) ∧
        ∀ launches s, Visits xs ops o m a (n+2) launches s →
          (∀ child ∈ launches, child = worker m a) ∧ cleanup s = some [] ∧
          (∃ t, project s = some t ∧ run o m a ops (n+2) t =
            some (n+2,.worker 14 35 (parent m a) (worker m a))) := by
  simp only [verifyLoop,Option.any_eq_true] at ok
  obtain ⟨p,read,accepted⟩ := ok
  obtain ⟨safeP,site⟩ := Bool.and_eq_true_iff.mp accepted
  obtain ⟨part,all⟩ := Bool.and_eq_true_iff.mp safeP
  simp only [Option.any_eq_true] at all
  obtain ⟨xs,got,_⟩ := all
  have exactCode := of_decide_eq_true (Bool.and_eq_true_iff.mp part).2
  have lock : verifyLock bs = true :=
    by simpa only [verifyLock,read,Option.any_some,part,Bool.true_and,Option.any_eq_true] using site
  rw [EchoLock.decodeExact] at read
  refine ⟨p,xs,setup,launch,Raw.uniqueAt read,lock,got,exactCode,fun o n m a =>
    ⟨setupResult o n m a,fun launches s visits => ?_⟩⟩
  obtain ⟨held,children⟩ := retained safeP got exactCode visits
  refine ⟨children,released held,parent m a,?_,launchResult o (n+2) m a⟩
  simp [project,held.1,held.2]

#print axioms loopFromBytes
#print axioms ordinary
#print axioms retained
#print axioms released
end Makoto.S1.EchoShared
