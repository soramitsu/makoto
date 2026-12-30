import HostHeapBoundedContract
import HostHeapBoundedInputs
import HostHeapEarlyCertified

/-! Use the symbolic branch proof for bodies with arbitrary inputs.
    Other bodies may use exhaustive execution from a finite domain.
    Called bodies always run on the actual stack of the caller, even
    when its own package row was proved by a different method. -/
namespace Makoto.S1.HostReserve.VC.Bounded
open Schema Raw Full HostLive HostBox
open Depth (Tracks)
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

open StaticBox
variable {p : Schema.Program} {f : Func} {bytes : List UInt8} {n i : Nat} {b : Budget}
  {code : Block} {args : List Full.Value}

def sample (p : Schema.Program) (b : Budget) (i : Nat) (args : List Full.Value) :=
  trial p ⟨i,args,b,0,0,Effects.World.finite [],Calls.noInput⟩

def row (p : Schema.Program) (n : Nat) (b : Budget) (f : Func) (i : Nat) :=
  f.body.isNone ||
    (f.ensures.all (Across.sameLength f) && (Early.measure p f n).isSome) ||
    each f 0 f.params.length (sample p b i)

def accepts (p : Schema.Program) (n : Nat) (b : Budget) :=
  Bridge.declarations p && GateRaw.Drive.bodyless p && closed p &&
    p.fns.zipIdx.all fun (f,i) => row p n b f i

def verify (bytes : List UInt8) (n : Nat) (b : Budget) : Option Schema.Program := do
  let p ← Raw.decodeAll bytes
  guard (accepts p n b = true)
  return p

variable [Raw.Full.Goal.Meaning]

theorem sufficient (read : Raw.decodeAll bytes = some p) (shut : closed p = true)
    (idx : p.fns[i]? = some f) (fn : f.body = some code)
    (good : Static.Admissible p f args) (ok : row p n b f i = true) :
    ∃ budget, ∀ next w input obs,
      Package.goals p ⟨i,args,budget,0,next,w,input⟩ obs false (Package.promises args) := by
  simp only [row,fn,Option.isNone_some,Bool.false_or,Bool.or_eq_true,Bool.and_eq_true,
    Option.isSome_iff_exists] at ok
  rcases ok with ⟨loans,cost,scan⟩|cover
  · refine ⟨⟨cost.ticks,cost.depth⟩,?_⟩
    intro next w input obs
    exact Fork.generateRoute read idx fn (Early.supported scan) good (.inr loans)
      (Nat.le_refl _) (Nat.le_refl _)
  · exact ⟨b,fun _ _ _ _ => generated shut (exhaustive good cover)⟩

theorem complete (read : Raw.decodeAll bytes = some p)
    (ok : accepts p n b = true) (next : Nat) : Package.AllGoals p next := by
  simp only [accepts,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨decl,hosts⟩,shut⟩,rows⟩ := ok
  intro i f code idx fn args good _ input
  have pass := List.all_eq_true.mp rows (f,i) (List.mk_mem_zipIdx_iff_getElem?.mpr idx)
  obtain ⟨budget,proof⟩ := sufficient read shut idx fn good pass
  have rectangle (obs : Obs) (world : Effects.World) (r : Budget) (pos : 0 < r.depth) :=
    Depth.rectangle decl hosts (Depth.promises args) (proof next world input obs) r pos
  constructor
  · intro r pos obs world
    exact Bound.exactCheck.mpr (rectangle obs world r pos).1
  · intro _
    refine ⟨budget.depth,budget.steps,?_⟩
    intro r pos depth time obs world
    exact Bound.exactCheck.mpr ((rectangle obs world r pos).2 depth time)

theorem certified (ok : verify bytes n b = some p) :
    (∀ q, Raw.Represents bytes q ↔ q = p) ∧
    ∀ next, Package.AllGoals p next ∧ Package.Correct p next := by
  simp only [verify,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,Option.pure_def,
    Option.some.injEq] at ok
  obtain ⟨p,read,_,pass,rfl⟩ := ok
  have run := complete read pass
  exact ⟨Raw.uniqueAt read,fun k => ⟨run k,Package.equivalent.mp (run k)⟩⟩

#print axioms sufficient
#print axioms complete
#print axioms certified

end Makoto.S1.HostReserve.VC.Bounded
