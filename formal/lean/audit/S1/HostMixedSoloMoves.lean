import HostMixedSoloTable

/-! Compute the deterministic alternatives for the entry task. Stop
    at a host or lock choice and retain both fork decisions. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Offset.Alone
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {i j n : Nat} {edge : Link}
    {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}


open HostReserve.VC (actual)
variable {o : Heap.Oracle} {req : HostBox.Request obs} {q : Node obs}
    {f : Schema.Func} {c : Raw.Config Raw.Window} {t : Store}
variable {m : Driver obs} {r u : Pool obs} {v : Node obs} {z : PoolState obs}

inductive Change (obs : Machine.Obs) where
  | again (r : Pool obs) (q : Node obs)
  | done (z : PoolState obs)
  | fork (deny grant : Pool obs)
  | blocked
  | wait

def move (m : Driver obs) (r : Pool obs) : Action obs → Change obs
  | .next v => .again (r.resume 1 10 v) v
  | .newCell cell k =>
    let u := k r.cells.next
    .again {r.resume 1 10 u with cells := r.cells.push cell} u
  | .intoInner j kind t k =>
    match Tasks.Selection.readCell r j kind t with
    | none => .blocked
    | some x => .again ((r.resume 1 10 (k x)).replaceCell j none) (k x)
  | .atomic j t op =>
    match Tasks.Selection.readCell r j .atomic t with
    | none => .blocked
    | some x =>
      let u := op.commit (m.wrap t) x
      .again ((r.resume 1 10 u.1).replaceCell j (some ⟨.atomic,t,u.2⟩)) u.1
  | .ret x => .done (.exit x)
  | .fault why => .done (.fault why)
  | .spawn t child k => .fork (Tasks.Selection.fork r 1 10 t child k false)
      (Tasks.Selection.fork r 1 10 t child k true)
  | .join .. => .blocked
  | .host .. | .withLock .. => .wait

def Acceptable (m : Driver obs) (r : Pool obs) : Change obs → Prop
  | .again s w => Only s w ∧ Safe m (.running s)
  | .done out => Safe m out
  | .fork a b => Safe m (.running a) ∧ Safe m (.running b)
  | .blocked => False
  | .wait => Safe m (.running r)

variable {act : Action obs}

theorem single (one : Tasks.Fire m r 1 10 act z)
    (uniq : ∀ y, Tasks.Fire m r 1 10 act y → y = z) :
    Enabled m r act ↔ Safe m z :=
  ⟨fun h => h.2 z one,fun ok => ⟨⟨z,one⟩,fun y other => (uniq y other).symm ▸ ok⟩⟩

theorem stuck (no : ∀ y, ¬ Tasks.Fire m r 1 10 act y) : ¬ Enabled m r act := by
  rintro ⟨⟨y,hit⟩,_⟩
  exact no y hit

theorem fork {tag : Nat} {child : Node obs} {k : Option Nat → Node obs} :
    Enabled m r (.spawn tag child k) ↔ Acceptable m r (move m r (.spawn tag child k)) := by
  constructor
  · intro safe
    exact ⟨safe.2 _ .spawnNo,safe.2 _ .spawnYes⟩
  intro both
  refine ⟨⟨_,.spawnNo⟩,?_⟩
  intro y fire
  cases fire
  · exact both.1
  · exact both.2


#print axioms single
#print axioms stuck
#print axioms fork
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Offset.Alone
