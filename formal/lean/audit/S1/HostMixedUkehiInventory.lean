import HostMixedStream

/-! The observations are the ordered bodies and the identifying fields
    from formal/lean/audit/S1/observers/goals.mkt. The normal form of every
    binder, hypothesis and claim still goes through the term comparison.
    Neither the observer nor its JSON reader is a Lean premise. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Ukehi
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192

structure Inventory where
  package : String
  entry : Nat
  rules : Nat
  bodies : List (Nat × String)
  goals : List Label
  deriving DecidableEq

/-- crates/ukehi/src/enumerate.rs, refinement_type, invokes wd_top.
    Restrict refinements to the ordered-counter predicate made only
    of comparison, lifts, fields and SelfValue. See Exec::wd in
    crates/ukehi/src/symex.rs. No other refinement is skipped. -/
def quiet (p : Schema.Program) (x : TypeDef × Nat) : Bool :=
  match x.1 with
  | .Refine _ => (StatsRefinement.recognize p x.2).isSome
  | _ => true

def supported (p : Schema.Program) (t : Packet) : Bool :=
  p.types.zipIdx.all (quiet p) &&
  p.fns.all (fun f => f.body.isSome == f.intrinsic.isNone) &&
  p.lemmas.isEmpty && t.lemmas.isEmpty &&
  t.functions.all (fun r => r.2.all (fun g => !(g.cls == .lemmaLaw)))

def inventory (p : Schema.Program) (t : Packet) (rs : List Row) (entry : Nat) : Inventory :=
  ⟨p.package,entry,2,owners p,(stream p t rs).map Prod.fst⟩

def agrees (a b : Inventory) : Bool :=
  decide (a = b ∧ (b.goals.map Label.id).Nodup)

def review (p : Schema.Program) (t : Packet) (seen : Inventory) : Option (List Row) := do
  guard (supported p t)
  let entry ← p.entry
  let rs ← (bodies p).mapM (decorate p)
  guard (agrees (inventory p t rs entry) seen)
  return rs

variable {p : Schema.Program} {t : Packet} {rs : List Row} {seen : Inventory}

theorem declared (ok : supported p t = true) {i : Nat} {r : RefineDef}
    (slot : p.types[i]? = some (.Refine r)) :
    ∃ l, StatsRefinement.Declared p i l := by
  simp only [supported,Bool.and_eq_true,List.all_eq_true] at ok
  have test := ok.1.1.1.1 (.Refine r,i) (List.mk_mem_zipIdx_iff_getElem?.mpr slot)
  obtain ⟨l,same⟩ := Option.isSome_iff_exists.mp
    (show (StatsRefinement.recognize p i).isSome = true from test)
  exact ⟨l,StatsRefinement.declared same⟩

theorem bodySlots (ok : supported p t = true) :
    bodies p = p.fns.zipIdx.filter (fun (f,_) => f.intrinsic.isNone) := by
  simp only [supported,Bool.and_eq_true,List.all_eq_true] at ok
  apply List.filter_congr
  rintro ⟨f,i⟩ hit
  exact eq_of_beq (ok.1.1.1.2 f (List.mem_of_getElem?
    (List.mk_mem_zipIdx_iff_getElem?.mp hit)))

theorem admitted : review p t seen = some rs ↔
    supported p t = true ∧ p.entry = some seen.entry ∧
    (bodies p).mapM (decorate p) = some rs ∧
    inventory p t rs seen.entry = seen ∧ (seen.goals.map Label.id).Nodup := by
  simp only [review,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    agrees,decide_eq_true_eq,Option.pure_def,Option.some.injEq]
  constructor
  · rintro ⟨_,ok,e,entry,_,rows,_,⟨same,unique⟩,rfl⟩
    cases same
    exact ⟨ok,entry,rows,rfl,unique⟩
  · rintro ⟨ok,entry,rows,same,unique⟩
    exact ⟨(),ok,_,entry,_,rows,(),⟨same,unique⟩,rfl⟩

#print axioms declared
#print axioms bodySlots
#print axioms admitted
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Ukehi
