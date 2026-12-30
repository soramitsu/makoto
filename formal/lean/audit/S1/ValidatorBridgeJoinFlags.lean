import ValidatorBridgeJoinLengths

/-! A host call returns an initialized status and can write a byte
    buffer. The static checker also proves those locals cannot own
    anything. Use a second walk to collect their initialization bits.
    Permit a different bit only at a type that proves ownership empty. -/
namespace Makoto.S1.ValidatorBridge.Flow.Joins.Interprocedural.Observation
open Schema Raw Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 4600000
set_option maxRecDepth 4096

open Static HostLive

def remarked (s : St) : St :=
  { s with maybe := s.maybe.zipIdx.map fun (m,i) => m || s.isWhole i }

def observe (p : Schema.Program) (f : Func) (route : Route) (check : Check) : Action :=
  let mark : Action := fun k s =>
    (route.action p f k s).map fun out =>
      if Machine.marked p k then {out with next := out.next.map remarked} else out
  fun k s => do
    guard (Calls.gentle f k)
    inspectWith p f mark check k s

def compatible (p : Schema.Program) (f : Func) (a b : St) : Bool :=
  decide ({a with maybe := b.maybe} = b ∧ a.maybe.length = b.maybe.length) &&
    f.locals.zipIdx.all fun (d,i) => a.may i == b.may i || free p false 64 d.ty

variable {p : Schema.Program} {f : Func} {a b : St} {s : Store}

theorem exchange (ok : compatible p f a b = true) : Sub p f a b := by
  obtain ⟨shape,marks⟩ := Bool.and_eq_true_iff.mp ok
  have same : {a with maybe := b.maybe} = b := (of_decide_eq_true shape).1
  intro store model
  rw [← same]
  refine ⟨model.size,model.typed,model.full,?_,model.clean,model.fact,model.index⟩
  intro l v clear here
  have len : l < f.locals.length := model.size ▸ (List.getElem?_eq_some_iff.mp here).choose
  have atLocal := List.getElem?_eq_getElem len
  have eq : b.may l = false := clear
  have mem : (f.locals[l],l) ∈ f.locals.zipIdx := by
    apply List.mem_iff_getElem?.mpr
    exact ⟨l,by simp [List.getElem?_zipIdx,atLocal]⟩
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp marks _ mem) with bits|owner
  · exact model.none l v ((beq_iff_eq.mp bits).trans eq) here
  exact freeOwners owner (model.typed l v _ here atLocal)

theorem equivalent (ok : compatible p f a b = true) : Models p f a s ↔ Models p f b s := by
  refine ⟨exchange ok s,exchange ?_ s⟩
  obtain ⟨shape,marks⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨same,size⟩ := of_decide_eq_true shape
  refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨?_,size.symm⟩,List.all_eq_true.mpr ?_⟩
  · rw [← same]
  · rintro ⟨d,i⟩ inside
    have x := List.all_eq_true.mp marks _ inside
    rcases Bool.or_eq_true_iff.mp x with bit|freeAt
    · exact Bool.or_eq_true_iff.mpr (.inl (beq_iff_eq.mpr (beq_iff_eq.mp bit).symm))
    exact Bool.or_eq_true_iff.mpr (.inr freeAt)

def ghostBits (f : Func) (seen : List Nat) (a : St) : St :=
  let known (i : Nat) :=
    seen.contains i && (f.locals[i]?).any fun d =>
      d.ghost && match d.ty with | .Seq _ => true | _ => false
  let mark := fun (xs : List Bool) => xs.zipIdx.map fun (x,i) => x || known i
  { a with whole := mark a.whole, maybe := mark a.maybe }

theorem ghostHole {seen : List Nat} {l : Nat} {v : Raw.Full.Value} (model : Models p f a s)
    (here : s.locals[l]? = some v) (change : (ghostBits f seen b).isWhole l ≠ b.isWhole l) :
    v = Raw.Full.empty := by
  simp only [ghostBits,St.isWhole,List.getElem?_map,List.getElem?_zipIdx,Nat.zero_add] at change
  cases bit : b.whole[l]? with
  | none => simp [bit] at change
  | some value =>
    cases h : f.locals[l]? with
    | none => simp [bit,h] at change
    | some d =>
      have ty := model.typed _ _ _ here h
      cases decl : d.ty <;> try simp [bit,h,decl] at change
      rw [decl] at ty
      cases ty
      rfl

#print axioms exchange
#print axioms equivalent
#print axioms ghostHole
end Makoto.S1.ValidatorBridge.Flow.Joins.Interprocedural.Observation
