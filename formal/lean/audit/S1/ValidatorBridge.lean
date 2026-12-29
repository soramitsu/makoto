import ValidatorBridgeDFS
import DataGoalReturn

/-! Validator::call_graphs for the executable functions of Schema.Program.
    Include every function and every nested executable block. The order of
    pending callees models popping a vector built from a BTreeSet.
    This is the function-graph test of E0910 only, not an ID, signature,
    effect, or decreases check. -/
namespace Makoto.S1.ValidatorBridge
open Schema Raw Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 2500000

mutual
def targets : Stmt → List Nat
  | ⟨.Call _ (.Fn i) _ _,_,_⟩ | ⟨.Spawn _ i _,_,_⟩ | ⟨.WithLock _ _ i _,_,_⟩ => [i]
  | ⟨.If _ yes no,_,_⟩ => targetsIn yes ++ targetsIn no
  | ⟨.While head _ _ _ body _,_,_⟩ => targetsIn head ++ targetsIn body
  | ⟨.Switch _ arms,_,_⟩ => targetsOf arms
  | _ => []

def targetsIn : List Stmt → List Nat
  | [] => []
  | x::xs => targets x ++ targetsIn xs

def targetsOf : List SwitchArm → List Nat
  | [] => []
  | ⟨_,body⟩::arms => targetsIn body ++ targetsOf arms
end

variable {p : Schema.Program} {i j : Nat} {f : Func} {code : Block}

def edges (f : Func) : List Nat := match f.body with
  | none => []
  | some body => (targetsIn body).eraseDups.mergeSort fun a b => decide (b ≤ a)

def graph (p : Schema.Program) : Graph := p.fns.map edges

def check (p : Schema.Program) : Bool := (traverse (graph p)).isSome

theorem edge_iff (fn : p.fns[i]? = some f) (run : f.body = some code) :
    j ∈ outgoing (graph p) i ↔ j ∈ targetsIn code ∧ j ≠ i := by
  simp [outgoing,graph,List.getD,List.getElem?_map,fn,edges,run,List.mem_eraseDups]

mutual
theorem includes (j : Nat) : ∀ x, j ∈ callees x → j ∈ targets x
  | ⟨.If _ a b,_,_⟩,hit | ⟨.While a _ _ _ b _,_,_⟩,hit => by
    simp only [callees,targets,List.mem_append] at hit ⊢
    exact Or.imp (includesIn j a) (includesIn j b) hit
  | ⟨.Switch _ arms,_,_⟩,hit => by
    simp only [callees,targets] at hit ⊢
    exact includesOf j arms hit
  | ⟨.Call _ (.Fn _) _ _,_,_⟩,hit => by simpa only [callees,targets] using hit
  | ⟨.Let ..,_,_⟩,hit | ⟨.BoundsCheck ..,_,_⟩,hit | ⟨.Assign ..,_,_⟩,hit | ⟨.Return ..,_,_⟩,hit
  | ⟨.Unreachable,_,_⟩,hit | ⟨.Ghost ..,_,_⟩,hit | ⟨.Break ..,_,_⟩,hit | ⟨.Continue ..,_,_⟩,hit
  | ⟨.VariantCheck ..,_,_⟩,hit | ⟨.RangeCheck ..,_,_⟩,hit | ⟨.Drop ..,_,_⟩,hit
  | ⟨.Spawn ..,_,_⟩,hit | ⟨.WithLock ..,_,_⟩,hit => by simp [callees] at hit

theorem includesIn (j : Nat) : ∀ xs, j ∈ calleesIn xs → j ∈ targetsIn xs
  | [],hit => by simp [calleesIn] at hit
  | x::xs,hit => by
    simp only [calleesIn,targetsIn,List.mem_append] at hit ⊢
    exact Or.imp (includes j x) (includesIn j xs) hit

theorem includesOf (j : Nat) : ∀ arms, j ∈ calleesOf arms → j ∈ targetsOf arms
  | [],hit => by simp [calleesOf] at hit
  | ⟨_,body⟩::arms,hit => by
    simp only [calleesOf,targetsOf,List.mem_append] at hit ⊢
    exact Or.imp (includesIn j body) (includesOf j arms) hit
end

/-- A single invariant for every edge, including calls made under a lock
    and launches, even in functions whose termination is not requested. -/
def Descends (p : Schema.Program) (level : Nat → Nat) : Prop :=
  ∀ i f code, p.fns[i]? = some f → f.body = some code →
    ∀ j ∈ targetsIn code, j = i ∨ level j < level i

theorem check_iff : check p = true ↔ ∃ level, Descends p level := by
  rw [check,order_iff]
  constructor
  · rintro ⟨level,lt⟩
    refine ⟨level,?_⟩
    intro i f code fn body j target
    by_cases eq : j = i
    · exact .inl eq
    have hi : i < (graph p).length := by
      simpa [graph] using (List.getElem?_eq_some_iff.mp fn).choose
    exact .inr (lt i hi j ((edge_iff fn body).mpr ⟨target,eq⟩))
  · rintro ⟨level,lt⟩
    refine ⟨level,?_⟩
    intro i hi j target
    have inside : i < p.fns.length := by simpa [graph] using hi
    have fn := List.getElem?_eq_getElem inside
    cases body : p.fns[i].body with
    | none => simp [graph,outgoing,List.getD,fn,edges,body] at target
    | some code =>
      obtain ⟨target,ne⟩ := (edge_iff fn body).mp target
      exact (lt _ _ _ fn body j target).resolve_left ne

theorem result (ok : check p = true) : ∃ level, Layered p level := by
  obtain ⟨level,lt⟩ := check_iff.mp ok
  exact ⟨level,fun i g body fn code _ k hit => lt i g body fn code k (includesIn k _ hit)⟩

/-- Package execution with layering furnished by the function-graph check.
    Obligations for direct recursion, effects and typing are unchanged. -/
theorem totalBytes [Meaning] {rule : Calls.Rule} {bytes : List UInt8} {args : List Raw.Full.Value}
    (read : decode bytes = some p) (law : Lawful rule)
    (accepted : Calls.accepts rule p = true) (settled : Settled p) (ok : check p = true)
    (index : p.fns[i]? = some f) (body : f.body = some code) (finite : f.mayDiverge = false)
    (good : Static.Admissible p f args) (pre : Requires p f args)
    (input : Calls.Oracle := Calls.noInput) :
    ∃ depth steps, ∀ b : Budget, depth ≤ b.depth → steps ≤ b.steps →
      ∀ fuel, rank b (⟨Raw.start machine i code,[],0⟩ : Config Window) < fuel →
        ∃ out, Calls.entry bytes i args b fuel input = .success out ∧
          Promises p f args out.memory.live.store out.value ∧ Calls.Ensures p i args b fuel out input := by
  obtain ⟨_,lowered⟩ := result ok
  exact totalBytesStack read law accepted settled lowered index body finite good pre input

#print axioms totalBytes
#print axioms edge_iff
#print axioms includesIn
#print axioms check_iff
#print axioms result
end Makoto.S1.ValidatorBridge
