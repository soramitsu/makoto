import RawOwnership

/-! Logical holes and their executable representation. A successful
    projected drop clears one complete subtree. Its representation stores
    a unit payload in the vacated field, leaving every sibling intact. -/
namespace Makoto.S1.Raw.Data
open Schema
set_option autoImplicit false
set_option maxHeartbeats 5000000

inductive Tag where
  | hole | unit | bit (b : Bool) | number (v : Int) (ty : IntTy)
  | record (id : Nat) | array | box (id : Nat)
  deriving DecidableEq

inductive Value where
  | node (tag : Tag) (children : List Value)

abbrev empty := Value.node .hole []
abbrev unit := Value.node .unit []
def number (i : Int) (t : IntTy) := Value.node (.number i t) []
def bit (b : Bool) := Value.node (.bit b) []
def boxed (id : Nat) (v : Value) := Value.node (.box id) [v]

def Value.children : Value → List Value
  | .node _ xs => xs

def Value.live : Value → Bool
  | .node tag xs => decide (tag ≠ .hole) && (xs.map Value.live).all id

def Value.owners : Value → List Nat
  | .node tag xs =>
    (match tag with | .box i => [i] | _ => []) ++ xs.flatMap Value.owners

def Value.physical : Value → Value
  | .node tag xs => .node (if tag = .hole then .unit else tag) (xs.map Value.physical)

def get : List Nat → Value → Option Value
  | [],v => some v
  | i::is,.node _ xs => do get is (← xs[i]?)

def patch : List Nat → Value → Value → Option Value
  | [],_,new => some new
  | i::is,.node tag xs,new => do
    let next ← patch is (← xs[i]?) new
    return .node tag (xs.set i next)

theorem livePhysical (v : Value) (ok : v.live = true) : v.physical = v := by
  cases h : v with
  | node tag xs =>
    rw [h] at ok
    simp [Value.live] at ok
    have same : xs.map Value.physical = xs := by
      calc
        _ = xs.map id := List.map_congr_left (fun x hx => livePhysical x (ok.2 x hx))
        _ = xs := by simp
    simp [Value.physical,ok.1,same]
termination_by sizeOf v
decreasing_by
  have := List.sizeOf_lt_of_mem hx
  subst v
  simp_wf
  omega

theorem reading (path : List Nat) (v x : Value) (seen : get path v = some x) :
    get path v.physical = some x.physical := by
  induction path generalizing v with
  | nil => cases seen; rfl
  | cons i is ih =>
    cases v with
    | node tag xs =>
      simp only [get,Option.bind_eq_bind,Option.bind_eq_some_iff] at seen
      obtain ⟨child,found,result⟩ := seen
      simp [get,Value.physical,found,ih child result]

theorem visible (path : List Nat) (v x : Value) (seen : get path v = some x)
    (live : x.live = true) : get path v.physical = some x := by
  rw [reading path v x seen,livePhysical x live]

theorem updated {path : List Nat} {v x w : Value} (ok : patch path v x = some w) :
    get path w = some x ∧ patch path v.physical x.physical = some w.physical := by
  induction path generalizing v w with
  | nil => cases ok; exact ⟨rfl,rfl⟩
  | cons i is ih =>
    cases v with
    | node tag xs =>
      simp only [patch,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
        Option.some.injEq] at ok
      obtain ⟨child,found,next,changed,rfl⟩ := ok
      obtain ⟨after,physical⟩ := ih changed
      have valid := (List.getElem?_eq_some_iff.mp found).choose
      constructor
      · simp [get,valid,after]
      · simp [patch,Value.physical,found,physical,List.map_set]

theorem hole {v w : Value} {path : List Nat} (ok : patch path v empty = some w) :
    get path w = some empty ∧ patch path v.physical unit = some w.physical :=
  by simpa [empty,unit,Value.physical] using updated ok

theorem intact {i j : Nat} {is rest : List Nat} {v x w : Value}
    (ok : patch (i::is) v x = some w) (other : j ≠ i) :
    get (j::rest) w = get (j::rest) v := by
  cases v with
  | node tag xs =>
    simp only [patch,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at ok
    obtain ⟨_,_,_,_,rfl⟩ := ok
    simp [get,Ne.symm other]

#print axioms livePhysical
#print axioms visible
#print axioms updated
#print axioms hole
#print axioms intact
end Makoto.S1.Raw.Data
