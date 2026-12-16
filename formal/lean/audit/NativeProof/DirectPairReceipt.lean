import audit.NativeProof.EvidenceRoundtrip

namespace NativeProof.DirectPairReceipt
open EvidenceReplay

abbrev SignedRow := List Int

def dot : SignedRow → List Int → Int
  | k :: ks, x :: xs => k * x + dot ks xs
  | _, _ => 0

def value (r : SignedRow) (xs : List Int) : Int :=
  r.headD 0 + dot r.tail xs

private theorem neg_dot (ks xs : List Int) : dot (ks.map Neg.neg) xs = -(dot ks xs) := by
  induction ks generalizing xs with
  | nil => simp [dot]
  | cons k ks ih =>
    cases xs <;> simp [dot, ih, Int.neg_mul] <;> omega

/-- Only two unit multipliers may survive. Zero weights retain their positions
in the certificate and in the alignment check against the full branch. -/
def pick (m : Matrix) (ws : Weights) : Option (SignedRow × SignedRow) := do
  guard (m.length = ws.length ∧ ws.all (fun w => w == 0 || w == 1))
  let [(a,_), (b,_)] := (m.zip ws).filter (fun p => p.2 != 0) | none
  return (a.map BitVec.toInt, b.map BitVec.toInt)

def conflict : SignedRow → SignedRow → Bool
  | c :: ks, d :: ls => decide (c + d < 0 ∧ ls = ks.map Neg.neg)
  | _, _ => false

theorem conflict_sound (a b : SignedRow) (good : conflict a b = true)
    (xs : List Int) (ha : 0 ≤ value a xs) (hb : 0 ≤ value b xs) : False := by
  cases a with
  | nil => cases good
  | cons c ks =>
    cases b with
    | nil => cases good
    | cons d ls =>
      obtain ⟨constant,rfl⟩ := of_decide_eq_true good
      simp only [value, List.headD_cons, List.tail_cons, neg_dot] at ha hb
      omega

def direct (e : Expected) (ws : Weights) : Cert := ⟨e,.direct,[],[],[],[ws],false⟩

/-- The caller supplies the observed single matrix. All multipliers, their
order, and the released identity come from the canonical input bytes. -/
private def fromBytes (e : Expected) (bytes : Bytes) (m : Matrix) : Option (SignedRow × SignedRow) := do
  let c ← EvidenceRead.read bytes
  guard (c.toExpected = e ∧ c.translation = .direct ∧
    c.parts.isEmpty ∧ c.steps.isEmpty ∧ c.cuts.isEmpty)
  let [ws] := c.weights | none
  pick m ws

def readPair (e : Expected) (bytes : Bytes) (m : Matrix) : Option (SignedRow × SignedRow) := do
  let pair ← fromBytes e bytes m
  guard (conflict pair.1 pair.2)
  return pair

theorem verified (e : Expected) (bytes : Bytes) (m : Matrix) (ws : Weights) (a b : SignedRow)
    (base : e.base.length = 32) (goal : e.goal.length = 32)
    (canonical : EvidenceWire.canonical (direct e ws) = some bytes)
    (found : pick m ws = some (a,b)) (good : conflict a b = true) :
    readPair e bytes m = some (a,b) := by
  have decoded := EvidenceRoundtrip.read_canonical (direct e ws) bytes base goal canonical
  simp [readPair, fromBytes, decoded, direct, found, good, guard]

theorem checked (e : Expected) (bytes : Bytes) (m : Matrix) (a b : SignedRow)
    (ok : readPair e bytes m = some (a,b)) (xs : List Int)
    (ha : 0 ≤ value a xs) (hb : 0 ≤ value b xs) : False := by
  simp only [readPair, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at ok
  obtain ⟨_,_,_,yes,rfl⟩ := ok
  exact conflict_sound _ _ (by simpa [guard] using yes) xs ha hb

end NativeProof.DirectPairReceipt
