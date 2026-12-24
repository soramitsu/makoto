import LoanForwardControls

namespace Makoto.S1.Loans.Nested.Borrow.Lengths.ForwardExample
open NativeProof CoreJson Forward
set_option autoImplicit false
set_option maxHeartbeats 100000000
set_option maxRecDepth 131072

def ids := [5,6,7,8,9]

theorem called (i : Nat) (mem : i ∈ ids) : (g.env id).lookup i = some (sig i) ∧
    (sig i).parameters = [0] ∧ (sig i).positive = [] ∧
    localTy (sig i).slots 0 = some (.Struct 1) := by
  simp only [ids,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by core_refl,by core_refl,by core_refl,by core_refl⟩

theorem entered (i : Nat) (mem : i ∈ ids) (l r : Row) :
    Starts (g.env id).toWorld (sig i) (input l r) := by
  obtain ⟨_,params,pos,decl⟩ := called i mem
  constructor
  · intro j ty x found seen
    cases j with
    | zero =>
      cases decl.symm.trans found
      cases seen
      exact deviceTyped l r
    | succ => simp [input] at seen
  · intro j seen
    simp [params] at seen
    subst j
    exact ⟨_,rfl⟩
  · intro j absent
    simp [params] at absent
    simp [input,absent]
  · simp [pos]

def byteOf : Value → Option Nat
  | .scalar (.num .u8 n) => do
    guard (0 ≤ n ∧ n ≤ 255)
    return n.toNat
  | _ => none

def flatten : Value → Option (List Nat)
  | .record 1 [.record 0 [.array l],.record 0 [.array r]] => do
    guard (l.length = 11 ∧ r.length = 11)
    (l ++ r).mapM byteOf
  | _ => none

def observed (i : Nat) (l r : Row) :=
  (effect (scripts i) (some (device l r))).bind flatten

theorem observation (i : Nat) (mem : i ∈ ids) (l r : Row) : ∃ fn t, p.fns[i]? = some fn ∧
    Summary.Result (post (g.env id) scripts) (g.env id) i (sig i) (input l r) t ∧
    (t 0).bind flatten = observed i l r ∧
    Trace p (g.env id) tickets i (sig i) (scope fn) none none ((g.env id).code i) (input l r) t := by
  obtain ⟨fn,t,source,result,history⟩ :=
    (checked p projected).2.2.2.2 _ _ (called i mem).1 _ (entered i mem l r)
  exact ⟨fn,t,source,result,congrArg (fun v => v.bind flatten) result.summary.2.2,history⟩

def sample (x offset : Nat) : Row := fun j => (x + (offset+j.val)*89).toUInt8

def examples : List (List Nat) :=
  ids.flatMap fun i => (List.range 256).map fun x =>
    let l := sample x 0
    let r := sample x 11
    [i] ++ (flatten (device l r)).getD [] ++ (observed i l r).getD []

end Makoto.S1.Loans.Nested.Borrow.Lengths.ForwardExample
