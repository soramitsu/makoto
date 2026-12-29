import HostHeapRecurRun

/-! Admit the recursive allocation procedure with a budget computed
    from the argument alone. Other functions keep the existing loop,
    straight-line, branch and finite-input rules. -/
namespace Makoto.S1.HostReserve.VC.Recur
open Schema Raw Full HostLive HostBox
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192

open Count (num)

variable {p : Schema.Program} {f : Func} {bytes : List UInt8} {n i : Nat} {b : Budget}
  {code : Block} {args : List Full.Value}

def row (p : Schema.Program) (n : Nat) (b : Budget) (f : Func) (i : Nat) :=
  (check p i f).isSome || Count.row p n b f i

def accepts (p : Schema.Program) (n : Nat) (b : Budget) :=
  Bridge.declarations p && GateRaw.Drive.bodyless p && Bounded.closed p &&
    p.fns.zipIdx.all fun (f,i) => row p n b f i

def verify (bytes : List UInt8) (n : Nat) (b : Budget) : Option Schema.Program := do
  let p ← Raw.decodeAll bytes
  guard (accepts p n b = true)
  return p

variable [Raw.Full.Goal.Meaning]

theorem sufficient (read : Raw.decodeAll bytes = some p) (shut : Bounded.closed p = true)
    (idx : p.fns[i]? = some f) (fn : f.body = some code)
    (good : Static.Admissible p f args) (ok : row p n b f i = true) :
    ∃ bounds, ∀ next w stdin obs,
      Package.goals p ⟨i,args,bounds,0,next,w,stdin⟩ obs false (Package.promises args) := by
  rcases Bool.or_eq_true_iff.mp ok with matched | older
  · obtain ⟨h,pass⟩ := Option.isSome_iff_exists.mp matched
    obtain ⟨aligned,ready⟩ := checked idx pass
    obtain ⟨k,rfl,bound⟩ := argument ready good
    refine ⟨budget k,fun next w stdin obs => ?_⟩
    exact goals (e := ⟨i,k,w,stdin⟩) (next := next) (obs := obs) ⟨ready,aligned,bound⟩ good
  · exact Count.sufficient read shut idx fn good older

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

end Makoto.S1.HostReserve.VC.Recur
