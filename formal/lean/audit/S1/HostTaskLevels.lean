import HostTaskEdges

/-! Compute a candidate level for each declaration, then independently
    check strict descent along every call, lock and spawn edge.
    Missing declarations and missing effect permissions have their
    own verdicts. A cyclic component cannot pass the strict check. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

def intrinsic : Intrinsic → Option Schema.Effect
  | .Host op => HostDispatch.effect op
  | .Heap op =>
    match op with
    | .VecTryReserve | .BoxTryNew | .SharedTryNew => some .Alloc
    | .VecEnvCopy => some .Env
    | .EnvLookup | .VecNew | .VecPush | .VecPop | .VecInsert | .VecRemove | .VecSwapRemove
    | .VecTruncate | .VecExtendFromSlice | .VecReverse | .VecCapacity | .SliceSwap
    | .SharedClone | .MemReplace | .MemSwap => none
  | .Sync op =>
    match op with
    | .MutexNew | .MutexIntoInner => none
    | .TaskJoin | .TaskDetach | .TaskCancel | .TaskYield | .TaskPark | .TaskUnpark
    | .TaskCurrent | .TaskId | .RuntimeWorkers | .AtomicNew | .AtomicLoad | .AtomicStore
    | .AtomicSwap | .AtomicCompareExchange | .AtomicFetchAddWrap | .AtomicIntoInner => some .Thread
  | .PrintInt | .PrintUint | .PrintBool | .PrintStr | .Println | .ReadByte
  | .PrintBytes | .EprintBytes => some .Io

def declaration (f : Func) :=
  match f.body,f.intrinsic with
  | some _,none | none,some _ => true
  | _,_ => false

def threads (k : Kind) (f : Func) :=
  match k with
  | .call => true
  | .lock => decide (Schema.Effect.Thread ∈ f.effects)
  | .spawn => decide (Schema.Effect.Thread ∈ f.effects ∧ Schema.Effect.Alloc ∈ f.effects)

def own (f : Func) := (f.intrinsic.bind intrinsic).toList.all fun e => decide (e ∈ f.effects)

def permits (p : Schema.Program) (f : Func) (d : Link) :=
  (p.fns[d.target]?).any fun g =>
    threads d.kind f && g.effects.all fun e => decide (e ∈ f.effects)

def declarations (p : Schema.Program) := p.fns.all fun f =>
  declaration f && (edges f).all fun d => (p.fns[d.target]?).isSome

def permissions (p : Schema.Program) := p.fns.all fun f =>
  own f && (edges f).all (permits p f)

def raiseAll (p : Schema.Program) (previous : List Nat) :=
  p.fns.map fun f => (edges f).foldl
    (fun height d => max height (previous[d.target]?.getD 0 + 1)) 0

def compute (p : Schema.Program) : Nat → List Nat
  | 0 => []
  | n+1 => raiseAll p (compute p n)

def index (values : List Nat) (i : Nat) := values[i]?.getD 0

def level (p : Schema.Program) := index (compute p p.fns.length)

def descends (p : Schema.Program) (height : Nat → Nat) :=
  p.fns.zipIdx.all fun pair =>
    (edges pair.1).all fun d => decide (height d.target < height pair.2)

inductive Verdict where
  | missingDeclaration
  | missingEffect
  | recursion
  | accepted
  deriving DecidableEq

def review (p : Schema.Program) : Verdict :=
  if !declarations p then .missingDeclaration
  else if !permissions p then .missingEffect
  else if !descends p (level p) then .recursion
  else .accepted

variable {p : Schema.Program} {f g : Func} {i j n : Nat} {edge : Link}
    {xs : List Stmt} {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}

theorem reviewed (ok : review p = .accepted) :
    declarations p = true ∧ permissions p = true ∧ descends p (level p) = true := by
  unfold review at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  simpa using And.intro (by assumption : ¬ (!declarations p) = true)
    (And.intro (by assumption : ¬ (!permissions p) = true)
      (by assumption : ¬ (!descends p (level p)) = true))

theorem lower (ok : review p = .accepted) (atF : p.fns[i]? = some f) (hit : edge ∈ edges f) :
    level p edge.target < level p i := by
  have found := List.all_eq_true.mp (reviewed ok).2.2 (f,i) (by
    simpa using (List.mem_zipIdx_iff_getElem?.mpr atF))
  exact of_decide_eq_true (List.all_eq_true.mp found edge hit)

#print axioms reviewed
#print axioms lower
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
