import ValidatorBridgeJoinNested

/-! Safety for the first-place join checker on complete programs in
    the single-frame static fragment. The verifier checks all
    syntactic branches, including untaken arms of switches and
    back edges at every round of a loop. -/
namespace Makoto.S1.ValidatorBridge.Flow.Joins
open Schema Raw Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192

open Static

def functionAt (p : Schema.Program) (f : Func) (fuel : Nat) : Bool :=
  decide (f.params.length ≤ f.locals.length) &&
  (f.params.zipIdx.all fun (param,i) => param.localId == i && decide (param.mode = .Value)) &&
  (f.locals.all fun l => !l.ghost && bounded p 64 l.ty && flat p 64 l.ty) &&
  bounded p 64 f.ret && flat p 64 f.ret &&
  match f.body with
  | none => false
  | some code => match scan p f fuel code (Static.begin f) with
    | some ⟨none,[]⟩ => true
    | _ => false

def acceptsAt (p : Schema.Program) (fuel : Nat) : Bool :=
  p.fns.all fun f => f.body.isNone || functionAt p f fuel

variable {p : Schema.Program} {f : Func} {fuel fid n k : Nat} {args : List Value}
variable {s t : Store} {c z : Config Window} {b : Budget} {why : Fault}

theorem functionOf (ok : functionAt p f fuel = true) : Static.function p f = true := by
  simp only [functionAt,Static.function,Bool.and_eq_true] at ok ⊢
  refine ⟨ok.1,?_⟩
  have last := ok.2
  split at last
  · contradiction
  · rename_i code body
    split at last
    · rename_i good
      simp only [body,scanned code good]
    contradiction

theorem accepted (ok : acceptsAt p fuel = true) : Static.accepts p = true := by
  apply List.all_eq_true.mpr
  intro fn member
  have valid := List.all_eq_true.mp ok fn member
  exact Bool.or_eq_true_iff.mpr ((Bool.or_eq_true_iff.mp valid).imp id functionOf)

theorem faults (ok : acceptsAt p fuel = true) (begins : Begins p fid args b f c s)
    (path : Live machine engine p f b k c s z t) (bad : Fails machine engine p f b z t why) :
    (why = .limit ∧ spent machine b z = true) ∨
      why ∈ [Fault.bounds,.overflow,.divZero,.shift,.variant,.unreachable] :=
  Static.neverInvalid (accepted ok) begins path bad

theorem progress (ok : acceptsAt p fuel = true) (begins : Begins p fid args b f c s)
    (path : Live machine engine p f b k c s z t) (room : spent machine b z = false) :
    Static.Safe (effectAt machine engine p f t z.live.stack) (Static.Ends p f b z) := by
  have checked := Static.ofAccepts (accepted ok) begins.2.1 begins.2.2.1
  have decl := Static.closedOf checked
  exact Static.advance decl (Static.remains decl (Static.entered checked begins) path) room

theorem fromBytes {bytes : List UInt8} {code : Block} (read : decode bytes = some p)
    (ok : acceptsAt p fuel = true) (index : p.fns[fid]? = some f) (body : f.body = some code)
    (good : Static.Admissible p f args) :
    (∃ out, entry bytes fid args b n = .success out ∧ Ensures p fid args b n out ∧
      out.memory.ids = [] ∧
      (out.value.owners ++ out.memory.retired).Perm (args.flatMap Value.owners) ∧
      (out.value.owners ++ out.memory.retired).Nodup) ∨
    ∃ why i ticks, entry bytes fid args b n = .rejected why i ticks ∧
      why ∈ [Fault.bounds,.overflow,.divZero,.shift,.variant,.unreachable,.limit] :=
  Static.fromBytes read (accepted ok) index body good

#print axioms functionOf
#print axioms accepted
#print axioms faults
#print axioms progress
#print axioms fromBytes
end Makoto.S1.ValidatorBridge.Flow.Joins
