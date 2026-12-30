import HostTypedDemandPreserve

/-! For each decoded recursive declaration, every reachable argument
    vector has the strict carriers and the original permissions, and
    every path terminates within the initial measure. -/
namespace Makoto.S1.Raw.Full.Goal.WindowsMeaning.Specifications.Demands.Typed
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

variable {p : Schema.Program} {r : Table} {m : Meaning} {f : Func} {v : View}
    {e a b : Spec} {z : Binder} {i j : Nat} {x y : Int} {g : SpecFn}
    {ds : List Image} {xs : List Int} {c : Clause}
variable {t : Schema.Ty} {w : IntTy} {d : Image} {bs : List UInt8} {ids : List Nat}

def recursion (g : SpecFn) (i : Nat) : Bool :=
  (decide (i = 0 ∧ g.params = [0,1] ∧ types g = [.Seq (.Int .U8),.MathInt] ∧
      route g = some .free) && EchoDecimal.body g.body) ||
  (decide (i = 0 ∧ g.params = [0] ∧ types g = [.Seq (.Int .U64)] ∧ route g = some .free) &&
      Demands.sum g.body) ||
  (decide (i = 1 ∧ types g = [.Seq (.Int .U8),.MathInt] ∧ route g = some .visit) &&
      Demands.visit g.body)

def scan (p : Schema.Program) : Bool :=
  p.specFns.zipIdx.all fun (g,i) => checkRole g && (!g.recursive || recursion g i)

def check (bs : List UInt8) (ids : List Nat) : Option (Schema.Program × Table) := do
  let (p,r) ← Demands.check bs ids
  guard (scan p)
  return (p,r)

theorem inspected (ok : check bs ids = some (p,r)) :
    Demands.check bs ids = some (p,r) ∧ scan p = true := by
  simp only [check,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq] at ok
  obtain ⟨⟨_,_⟩,found,_,used,eq⟩ := ok
  cases eq
  exact ⟨found,used⟩

theorem atFn (ok : check bs ids = some (p,r)) (idx : p.specFns[i]? = some g) :
    checkRole g = true ∧ (g.recursive = true → recursion g i = true) := by
  have hit := List.all_eq_true.mp (inspected ok).2 (g,i) (List.mem_zipIdx_iff_getElem?.mpr idx)
  obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp hit
  refine ⟨left,fun live => ?_⟩
  simpa only [live,Bool.not_true,Bool.false_or] using right

theorem inhabited (ok : check bs ids = some (p,r)) (idx : p.specFns[i]? = some g) :
    ∃ ds : List Image, ds.length = g.params.length ∧ Ready p i g ds ∧ Application p m i ds := by
  obtain ⟨args,ready⟩ := typed idx (atFn ok idx).1
  exact ⟨args,arity ready.2.1,ready,definitions (inspected ok).1 ready.2.2⟩

theorem closed (ok : check bs ids = some (p,r)) (live : g.recursive = true)
    (ready : Ready p i g ds) : Closed p m i g ds := by
  have shape := (atFn ok ready.1).2 live
  simp only [recursion,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at shape
  rcases shape with (⟨⟨rfl,params,typesOK,rt⟩,e⟩ | ⟨⟨rfl,params,typesOK,rt⟩,e⟩) | ⟨⟨rfl,typesOK,rt⟩,e⟩
  · exact echo e params typesOK rt ready
  · exact ledger e params typesOK rt ready
  exact workspace e typesOK rt ready

inductive Reached (p : Schema.Program) (m : Meaning) (i : Nat) (g : SpecFn)
    (start : List Image) : Nat → List Image → Prop where
  | root : Reached p m i g start 0 start
  | next {n : Nat} {ds es : List Image} {children : List (List Image)}
      (path : Reached p m i g start n ds)
      (found : edges p m (.given g ds) i g.body = some children)
      (member : es ∈ children) : Reached p m i g start (n+1) es

variable {es : List Image} {n : Nat}

theorem preserved (ok : check bs ids = some (p,r)) (live : g.recursive = true)
    (ready : Ready p i g ds) (path : Reached p m i g ds n es) :
    Ready p i g es ∧ rank es + n ≤ rank ds ∧ Application p m i es := by
  induction path with
  | root => exact ⟨ready,by simp,definitions (inspected ok).1 ready.2.2⟩
  | next _ found member ih =>
    obtain ⟨next,view,_,safe⟩ := closed (m:=m) ok live ih.1
    cases Option.some.inj (view.symm.trans found)
    obtain ⟨new,smaller⟩ := safe _ member
    exact ⟨new,by have := ih.2.1; omega,definitions (inspected ok).1 new.2.2⟩

theorem terminates (ok : check bs ids = some (p,r)) (live : g.recursive = true)
    (ready : Ready p i g ds) :
    ∃ n es, Reached p m i g ds n es ∧ n ≤ rank ds ∧ edges p m (.given g es) i g.body = some [] := by
  have extend : ∀ remaining n es, Reached p m i g ds n es → rank es ≤ remaining →
      ∃ k last, Reached p m i g ds k last ∧ k ≤ rank ds ∧
        edges p m (.given g last) i g.body = some [] := by
    intro remaining
    induction remaining with
    | zero =>
      intro n es path bound
      obtain ⟨valid,cost,_⟩ := preserved ok live ready path
      obtain ⟨children,found,_,safe⟩ := closed (m:=m) ok live valid
      cases children with
      | nil => exact ⟨n,es,path,by omega,found⟩
      | cons head _ => have := (safe head List.mem_cons_self).2; omega
    | succ _ ih =>
      intro n es path bound
      obtain ⟨valid,cost,_⟩ := preserved ok live ready path
      obtain ⟨children,found,_,safe⟩ := closed (m:=m) ok live valid
      cases children with
      | nil => exact ⟨n,es,path,by omega,found⟩
      | cons head _ =>
        have := (safe head List.mem_cons_self).2
        exact ih (n+1) head (.next path found List.mem_cons_self) (by omega)
  exact extend _ 0 ds .root (Nat.le_refl _)

#print axioms inhabited
#print axioms closed
#print axioms preserved
#print axioms terminates
end Makoto.S1.Raw.Full.Goal.WindowsMeaning.Specifications.Demands.Typed
