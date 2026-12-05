import audit.NativeProof.MixedParser

namespace NativeProof.MixedVisitLimits
open RawGround

def maxTerms : Nat := 4096
def maxDepth : Nat := 128

/-- Preorder of term calls for the fully visited mixed scalar fragment. Applying
the unary builtin visits its argument directly, without visiting the const head. -/
def term (d : Nat) (r : Raw) : List Nat :=
  match r with
  | .unary _ a => d :: term (d+1) a
  | .infixOp _ a b | .letE _ _ a b => d :: (term (d+1) a ++ term (d+1) b)
  | .app (.const name) [a] =>
    if name = "Makoto.toBool" ∨ name = "decide" then d :: term (d+1) a else [d]
  | _ => [d]
termination_by sizeOf r

/-- A top-level equality premise visits the root manually and both operands at
depth one, then dispatches their values directly without a second root visit. -/
def hypothesis : Raw → List Nat
  | .infixOp .eq a b => 0 :: (term 1 a ++ term 1 b)
  | r => term 0 r

theorem hypothesis_root (r : Raw) : hypothesis r = term 0 r := by
  cases r <;> try rfl
  case infixOp op a b => cases op <;> first | rfl | simp [hypothesis,term]

def trace (claim : Raw) (ps : List Raw) := term 0 claim ++ ps.flatMap hypothesis

/-- Separate typed traversal, including the two arithmetic subtrees of a
comparison. The operation selection does not add further syntax visits. -/
def integer (d : Nat) : MixedInteger.Expr → List Nat
  | .lit _ | .var _ => [d]
  | .neg a => d :: integer (d+1) a
  | .bin _ a b | .bind _ a b => d :: (integer (d+1) a ++ integer (d+1) b)

theorem integer_raw (e : MixedInteger.Expr) (d : Nat) :
    term d (MixedIntegerRaw.raw e) = integer d e := by
  induction e generalizing d <;> simp_all [MixedIntegerRaw.raw,term,integer]

def scalar (d : Nat) : MixedScalar.Term tag → List Nat
  | .input (.comparison _ a b) => d :: (integer (d+1) a ++ integer (d+1) b)
  | .input (.global _ _) | .localVar _ _ | .literal _ _ => [d]
  | .neg a | .toBool a | .decideBool a => d :: scalar (d+1) a
  | .binary _ a b | .bind _ a b => d :: (scalar (d+1) a ++ scalar (d+1) b)

theorem scalar_raw (e : MixedScalar.Term tag) (d : Nat) :
    term d (MixedScalarRaw.raw e) = scalar d e := by
  induction e generalizing d with
  | input x => cases x <;> simp [MixedScalarRaw.raw,term,scalar,integer_raw]
  | localVar => simp [MixedScalarRaw.raw,term,scalar]
  | literal t b => cases t <;> simp [MixedScalarRaw.raw,term,scalar]
  | neg e ih => simp [MixedScalarRaw.raw,term,scalar,ih]
  | toBool e ih | decideBool e ih => simp [MixedScalarRaw.raw,term,scalar,ih]
  | binary op a b ia ib => simp [MixedScalarRaw.raw,term,scalar,ia,ib]
  | bind id a b ia ib => simp [MixedScalarRaw.raw,term,scalar,ia,ib]

theorem parsed_trace (f : Nat) (b : MixedInteger.Decls) (r : Raw)
    (p : {e : MixedScalar.Term .prop // MixedScalarRaw.raw e = r ∧ MixedScalarRaw.admitted f b e = true})
    (_accepted : MixedParser.formula f b r = some p) (d : Nat) : term d r = scalar d p.val := by
  exact (congrArg (term d) p.property.1.symm).trans (scalar_raw p.val d)

/-- Replay the production visit guard on one counter shared across all roots. -/
def walk (n : Nat) : List Nat → Option Nat
  | [] => some n
  | d :: ds => if n+1 > maxTerms ∨ d > maxDepth then none else walk (n+1) ds

/-- The rejecting call itself is counted. Later siblings are skipped. -/
def attempted (n : Nat) : List Nat → List Nat
  | [] => []
  | d :: ds => if n+1 > maxTerms ∨ d > maxDepth then [d] else d :: attempted (n+1) ds

theorem all_attempted (n : Nat) (ds : List Nat) (ok : walk n ds = some k) : attempted n ds = ds := by
  induction ds generalizing n with
  | nil => rfl
  | cons d ds ih =>
    by_cases bad : n+1 > maxTerms ∨ d > maxDepth
    · simp [walk,bad] at ok
    · simp [attempted,bad,ih _ (by simpa [walk,bad] using ok)]

theorem walk_append (n : Nat) (first rest : List Nat) :
    walk n (first ++ rest) = (walk n first).bind (fun k => walk k rest) := by
  induction first generalizing n with
  | nil => rfl
  | cons d ds ih =>
    by_cases rejected : n+1 > maxTerms ∨ d > maxDepth <;> simp [walk,rejected,ih]

theorem walk_iff (n : Nat) (ds : List Nat) (start : n ≤ maxTerms) (k : Nat) :
    walk n ds = some k ↔ k = n+ds.length ∧ n+ds.length ≤ maxTerms ∧ ∀ d ∈ ds, d ≤ maxDepth := by
  induction ds generalizing n with
  | nil => simp [walk,start,eq_comm]
  | cons d ds ih =>
    by_cases room : n+1 ≤ maxTerms
    · by_cases low : d ≤ maxDepth
      · have ok : ¬(n+1 > maxTerms ∨ d > maxDepth) := by omega
        simp [walk,ok,ih _ room,low,Nat.add_assoc,Nat.add_comm 1]
      · simp [walk,Nat.lt_of_not_ge low,low]
    · have full : maxTerms < n+1 := Nat.lt_of_not_ge room
      have overflow : ¬ n + (ds.length+1) ≤ maxTerms := by omega
      simp [walk,full,overflow]

def deepest (ds : List Nat) := ds.foldr max 0

theorem deepest_le (ds : List Nat) (limit : Nat) :
    deepest ds ≤ limit ↔ ∀ d ∈ ds, d ≤ limit := by
  induction ds with
  | nil => simp [deepest]
  | cons d ds ih => simpa only [deepest,List.foldr_cons,Nat.max_le,List.forall_mem_cons] using
      and_congr_right (fun _ : d ≤ limit => ih)

def eligible (claim : Raw) (ps : List Raw) : Bool :=
  let ds := trace claim ps
  decide (ds.length ≤ maxTerms ∧ deepest ds ≤ maxDepth)

theorem eligible_iff (claim : Raw) (ps : List Raw) :
    eligible claim ps = true ↔ walk 0 (trace claim ps) = some (trace claim ps).length := by
  simp [eligible,walk_iff _ _ (Nat.zero_le _) _,deepest_le]

theorem count_boundary (ds : List Nat) (size : ds.length = 4096) (safe : ∀ d ∈ ds, d ≤ maxDepth) :
    walk 0 ds = some 4096 ∧ ∀ d, walk 0 (ds ++ [d]) = none := by
  have full := (walk_iff 0 ds (Nat.zero_le _) 4096).mpr ⟨by simp [size],by simp [size,maxTerms],safe⟩
  exact ⟨full,fun d => by simp [walk_append,full,walk,maxTerms]⟩

theorem depth_boundary (n : Nat) (room : n < maxTerms) :
    walk n [128] = some (n+1) ∧ walk n [129] = none := by
  have fits : ¬ n+1 > maxTerms := by omega
  simp [walk,fits,maxDepth]

end NativeProof.MixedVisitLimits
