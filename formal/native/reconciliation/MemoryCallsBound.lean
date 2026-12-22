import MemoryCallsObserved

/-! All reached execute_* memory requests and both projected bodies.
The first equality reconciles keys with the previously checked effect
tables. The second checks every program, including both arms of both
feature tests wherever present. -/
namespace NiuePay.MemoryCalls
open SailFields (Call)
open SailMemory (Plan)
open Observed (rows)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 500000000

def distinct (p : Plan) : Bool := p.store || !p.pair || p.d != p.second

def extract (p : Plan) : Option Paths := do
  guard (supported p)
  guard (distinct p)
  return paths p (← p.offset)

def keys (tag : Nat) : Prop :=
  (rows tag).map Prod.fst = (Effects.entries tag).map Prod.fst

def checked (tag : Nat) : Prop :=
  (rows tag).map (fun x => (Body.access (tag,x.1)).bind extract) =
  (rows tag).map (fun x => some x.2)

theorem tables (tag : Nat) (lo : 17 ≤ tag) (hi : tag ≤ 22) :
    keys tag ∧ checked tag := by
  have e : tag = 17 ∨ tag = 18 ∨ tag = 19 ∨ tag = 20 ∨ tag = 21 ∨ tag = 22 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨rfl,rfl⟩

def lookup (req : Call) : Option Paths :=
  ((rows req.1).find? (fun x => x.1 == req.2)).map Prod.snd

theorem fromMemory {req : Call} {pc : Nat} {p : Plan}
    (plan : Body.action pc req = some (.mem p)) :
    17 ≤ req.1 ∧ req.1 ≤ 22 ∧ Body.access req = some p := by
  simp only [Body.action,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at plan
  split at plan
  · obtain ⟨_,_,e⟩ := Option.map_eq_some_iff.mp plan
    contradiction
  split at plan
  · obtain ⟨_,_,e⟩ := Option.map_eq_some_iff.mp plan
    contradiction
  split at plan
  · obtain ⟨_,_,e⟩ := Option.map_eq_some_iff.mp plan
    contradiction
  split at plan
  · obtain ⟨_,_,e⟩ := Option.map_eq_some_iff.mp plan
    contradiction
  obtain ⟨q,h,e⟩ := Option.map_eq_some_iff.mp plan
  cases e
  exact ⟨by omega,by omega,h⟩

theorem bound {req : Call} {pc : Nat} {p : Plan} {t : Effects.Tree}
    (plan : Body.action pc req = some (.mem p)) (hit : Effects.lookup req = some t) :
    ∃ off, p.offset = some off ∧ supported p = true ∧ distinct p = true ∧
      lookup req = some (paths p off) := by
  obtain ⟨lo,hi,mem⟩ := fromMemory plan
  obtain ⟨eq,ok⟩ := tables req.1 lo hi
  obtain ⟨x,found,_⟩ := Option.map_eq_some_iff.mp hit
  have fx := List.find?_some found
  have key : x.1 = req.2 := beq_iff_eq.mp fx
  unfold keys at eq
  unfold checked at ok
  have present : req.2 ∈ (rows req.1).map Prod.fst := by
    rw [eq]
    exact List.mem_map.mpr ⟨x,List.mem_of_find?_eq_some found,key⟩
  obtain ⟨y,m,ykey⟩ := List.mem_map.mp present
  have has : ((rows req.1).find? (fun x => x.1 == req.2)).isSome :=
    List.find?_isSome.mpr ⟨y,m,beq_iff_eq.mpr ykey⟩
  obtain ⟨z,seen⟩ := Option.isSome_iff_exists.mp has
  have fz := List.find?_some seen
  have zk : z.1 = req.2 := beq_iff_eq.mp fz
  have row := List.map_inj_left.mp ok z (List.mem_of_find?_eq_some seen)
  rw [zk,show (req.1,req.2) = req by rfl,mem,Option.bind_some] at row
  cases off : p.offset with
  | none => simp [extract,off] at row
  | some d =>
    cases sup : supported p with
    | false => simp [extract,sup,guard,failure] at row
    | true =>
      cases unique : distinct p with
      | false => simp [extract,sup,unique,guard,failure] at row
      | true =>
        simp [extract,sup,unique,guard,off] at row
        exact ⟨d,rfl,rfl,rfl,by simp [lookup,seen,row]⟩

#print axioms tables
#print axioms fromMemory
#print axioms bound
end NiuePay.MemoryCalls
