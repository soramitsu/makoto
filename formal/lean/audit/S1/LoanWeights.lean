import LoanCounterGoals
import CoreVCNativeShortWire

/-! Transfer each decoded weight by following the ordered rows of two
matrices. The expanded host call and the smaller semantic proof have
separate checks. No receipt for the smaller goal is needed. -/
namespace Makoto.S1.Bridge.LoanGoals.LoanWeights
open CoreVC.Native NativeProof EvidenceReplay HostMatrixSource
set_option autoImplicit false

def columns (b : Expanded) : List Bool := true :: b.binders.map (fun s => s.2.isSome)

def places (b : Expanded) : List Nat :=
  (List.range b.binders.length).filter fun i => (b.binders[i]?.bind Prod.snd).isSome

def select (keep : List Bool) (r : List Coeff) : List Coeff :=
  (keep.zip r).filterMap (fun (k,x) => if k then some x else none)

def zero (xs : List Coeff) := xs.all (fun x => x == 0)

/-- Keep every scalar row, including rows whose witness entry is zero.
Discard only a row with no scalar or constant term and weight zero. -/
inductive Rows (ks : List Bool) : Matrix → Weights → Matrix → Weights → Prop where
  | nil : Rows ks [] [] [] []
  | scalar {r : List Coeff} {w : Weight} {m n : Matrix} {u v : Weights}
      (width : ks.length = r.length)
      (separate : zero (select (ks.map (!·)) r) = true)
      (rest : Rows ks m u n v) :
      Rows ks (r::m) (w::u) (select ks r :: n) (w::v)
  | aggregate {r : List Coeff} {m n : Matrix} {u v : Weights}
      (width : ks.length = r.length)
      (separate : zero (select ks r) = true)
      (rest : Rows ks m u n v) :
      Rows ks (r::m) (0::u) n v

/-- The relation preserves the full sequence of nonzero host weights. -/
theorem Rows.active {ks : List Bool} {m n : Matrix} {u v : Weights} (h : Rows ks m u n v) :
    u.filter (· != 0) = v.filter (· != 0) := by
  induction h with
  | nil => rfl
  | scalar _ _ _ ih => simp only [List.filter_cons,ih]
  | aggregate _ _ _ ih => simpa using ih

def align (ks : List Bool) : Matrix → Weights → Matrix → Option Weights
  | [], [], [] => some []
  | r::m, w::u, n => do
    guard (ks.length = r.length)
    if zero (select (ks.map (!·)) r) then
      let s::t := n | none
      guard (select ks r = s)
      return w :: (← align ks m u t)
    else
      guard (w = 0 ∧ zero (select ks r) = true)
      align ks m u n
  | _, _, _ => none

theorem aligned {ks : List Bool} {m n : Matrix} {u v : Weights}
    (h : align ks m u n = some v) : Rows ks m u n v := by
  induction m generalizing u n v with
  | nil =>
    cases u <;> cases n <;> simp [align] at h
    subst v
    exact .nil
  | cons r m ih =>
    cases u with
    | nil => contradiction
    | cons w u =>
      simp only [align,bind,Option.bind_eq_some_iff,guard] at h
      obtain ⟨_,width,tail⟩ := h
      split at width
      next size =>
        split at tail
        next sparse =>
          cases n with
          | nil => contradiction
          | cons s t =>
            simp only [Option.bind_eq_some_iff,pure,Option.some.injEq] at tail
            obtain ⟨_,same,z,ok,rfl⟩ := tail
            split at same
            next eq =>
              subst s
              exact .scalar size sparse (ih ok)
            contradiction
        next =>
          simp only [Option.bind_eq_some_iff] at tail
          obtain ⟨_,skip,ok⟩ := tail
          split at skip
          next clear =>
            obtain ⟨rfl,hz⟩ := clear
            exact .aggregate size hz (ih ok)
          contradiction
      contradiction

def project (ks : List Bool) : List Matrix → List Weights → List Matrix → Option (List Weights)
  | [], [], [] => some []
  | m::ms, u::us, n::ns => do
    let v ← align ks m u n
    return v :: (← project ks ms us ns)
  | _, _, _ => none

inductive Ordered (ks : List Bool) :
    List Matrix → List Weights → List Matrix → List Weights → Prop where
  | nil : Ordered ks [] [] [] []
  | cons {m n ms ns u v us vs} (head : Rows ks m u n v) (rest : Ordered ks ms us ns vs) :
      Ordered ks (m::ms) (u::us) (n::ns) (v::vs)

theorem ordered {ks : List Bool} {ms ns : List Matrix} {us vs : List Weights}
    (h : project ks ms us ns = some vs) : Ordered ks ms us ns vs := by
  induction ms generalizing us ns vs with
  | nil =>
    cases us <;> cases ns <;> simp [project] at h
    subst vs
    exact .nil
  | cons m ms ih =>
    cases us <;> cases ns <;> simp [project,bind,Option.bind_eq_some_iff] at h
    obtain ⟨_,aa,_,bb,rfl⟩ := h
    exact .cons (aligned aa) (ih bb)

end Makoto.S1.Bridge.LoanGoals.LoanWeights
