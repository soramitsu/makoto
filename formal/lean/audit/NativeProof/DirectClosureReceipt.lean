import audit.NativeProof.EvidenceRoundtrip
import audit.NativeProof.MixedReceipt

namespace NativeProof.DirectClosureReceipt
open EvidenceReplay
set_option linter.unusedSimpArgs false

/-- Normalized graph atoms keep their observed IDs. Arithmetic rows give the
interpretation of those atoms for the original ordered source binders. -/
inductive Form where
  | atom (id : Nat) | literal (b : Bool) | neg (p : Form)
  | both (a b : Form) | either (a b : Form) | equiv (a b : Form)
  deriving DecidableEq

def holds (v : Nat → Prop) : Form → Prop
  | .atom i => v i | .literal b => if b then True else False | .neg p => ¬holds v p
  | .both a b => holds v a ∧ holds v b | .either a b => holds v a ∨ holds v b
  | .equiv a b => holds v a ↔ holds v b

def signed (v : Nat → Prop) (p : Form × Bool) := if p.2 then holds v p.1 else ¬ holds v p.1

def project : Form → Bool → List (Form × Bool)
  | p,s => (p,s) :: match p with
    | .neg a => project a (!s)
    | .both a b => if s then project a true ++ project b true else []
    | .either a b => if s then [] else project a false ++ project b false
    | _ => []

theorem project_sound (v : Nat → Prop) (p : Form) (s : Bool) (h : signed v (p,s)) :
    ∀ z ∈ project p s, signed v z := by
  induction p generalizing s with
  | atom | literal | equiv =>
    simpa [project] using h
  | neg x ih =>
    cases s <;> simp only [project,List.mem_cons, Bool.not_false,Bool.not_true] <;>
      intro z hz <;> rcases hz with rfl | hz
    · exact h
    · exact ih true (by simpa [signed,holds] using h) z hz
    · exact h
    · exact ih false (by simpa [signed,holds] using h) z hz
  | both a b ia ib =>
    cases s
    · simpa [project] using h
    · obtain ⟨x,y⟩ : holds v a ∧ holds v b := h
      intro z hz
      simp only [project,if_true,List.mem_cons,List.mem_append] at hz
      rcases hz with rfl | hx | hy
      · exact ⟨x,y⟩
      · exact ia true x z hx
      · exact ib true y z hy
  | either a b ia ib =>
    cases s
    · have hn : ¬(holds v a ∨ holds v b) := h
      intro z hz
      simp only [project,Bool.false_eq_true,if_false,List.mem_cons,List.mem_append] at hz
      rcases hz with rfl | hx | hy
      · exact hn
      · exact ia false (fun x => hn (.inl x)) z hx
      · exact ib false (fun y => hn (.inr y)) z hy
    · simpa [project] using h

def proves (facts : List (Form × Bool)) : Form → Bool → Bool
  | p,s => decide ((p,s) ∈ facts) || match p with
    | .literal b => b == s
    | .neg a => proves facts a (!s)
    | .both a b => if s then proves facts a true && proves facts b true else proves facts a false || proves facts b false
    | .either a b => if s then proves facts a true || proves facts b true else proves facts a false && proves facts b false
    | _ => false

theorem proves_sound (v : Nat → Prop) (facts : List (Form × Bool)) (ok : ∀ z ∈ facts, signed v z)
    (p : Form) (s : Bool) (yes : proves facts p s = true) : signed v (p,s) := by
  classical
  induction p generalizing s with
  | atom | literal | equiv | neg | both | either =>
    first | exact ok _ (of_decide_eq_true (by simpa [proves] using yes)) | skip
    all_goals
      simp only [proves, Bool.or_eq_true, decide_eq_true_eq] at yes
      rcases yes with h | t
      · exact ok _ h
    all_goals
      cases s <;> simp [signed,holds] at * <;> grind

def atoms : Form → List Nat
  | .atom i => [i] | .literal _ => [] | .neg p => atoms p
  | .both a b | .either a b | .equiv a b => atoms a ++ atoms b

def truth (mask : List Nat) : Form → Bool
  | .atom i => decide (i ∈ mask) | .literal b => b | .neg p => !(truth mask p)
  | .both a b => truth mask a && truth mask b | .either a b => truth mask a || truth mask b
  | .equiv a b => truth mask a == truth mask b

theorem truth_sound (mask : List Nat) (v : Nat → Prop) (p : Form)
    (bound : ∀ i ∈ atoms p, i ∈ mask ↔ v i) : truth mask p = true ↔ holds v p := by
  induction p with
  | atom i => simpa [truth,holds] using bound i (by simp [atoms])
  | literal b => cases b <;> simp [truth,holds]
  | neg p ih =>
    have h := ih bound
    cases hx : truth mask p <;> simp_all [truth,holds]
  | both a b ia ib | either a b ia ib | equiv a b ia ib =>
    have l := ia (fun i h => bound i (by simp [atoms,h]))
    have r := ib (fun i h => bound i (by simp [atoms,h]))
    cases ha : truth mask a <;> cases hb : truth mask b <;> simp_all [truth,holds,ha,hb]

def masks : List Nat → List (List Nat)
  | [] => [[]]
  | i::is => let tail := masks is; tail ++ tail.map (i :: ·)

theorem filtered_mem (v : Nat → Bool) (ids : List Nat) : ids.filter v ∈ masks ids := by
  induction ids with
  | nil => simp [masks]
  | cons i is ih => cases h : v i <;> simp_all [masks,List.filter_cons,h]

def table (ps : List Form) (g : Form) : Bool :=
  let ids := (atoms g ++ ps.flatMap atoms).eraseDups
  decide (ids.length ≤ 12) && (masks ids).all (fun m => !(ps.all (truth m)) || truth m g)

theorem table_sound (ps : List Form) (g : Form) (good : table ps g = true) (v : Nat → Prop)
    (hyps : ∀ p ∈ ps, holds v p) : holds v g := by
  classical
  let ids := (atoms g ++ ps.flatMap atoms).eraseDups
  let mask := ids.filter (fun i => decide (v i))
  have m : mask ∈ masks ids := filtered_mem _ _
  have all : (masks ids).all (fun m => !(ps.all (truth m)) || truth m g) = true := by
    unfold table at good
    simp only [Bool.and_eq_true] at good
    exact good.2
  have binding (i) (included : i ∈ ids) : i ∈ mask ↔ v i := by simp [mask,included]
  have actual := List.all_eq_true.mp all mask m
  have positive : ps.all (truth mask) = true := by
    apply List.all_eq_true.mpr
    intro p hp
    exact (truth_sound mask v p (fun i hi => binding i (by simp [ids]; right; exact ⟨p,hp,hi⟩))).mpr (hyps p hp)
  have claim := truth_sound mask v g (fun i hi => binding i (by simp [ids,hi]))
  exact claim.mp (by simpa [positive] using actual)

def closes (premises : List Form) (claim : Form) :=
  proves (premises.flatMap (project · true)) claim true || table premises claim

theorem closes_sound (ps : List Form) (claim : Form) (done : closes ps claim = true)
    (v : Nat → Prop) (hyp : ∀ p ∈ ps, holds v p) : holds v claim := by
  simp only [closes, Bool.or_eq_true] at done
  rcases done with quick | complete
  · apply proves_sound v _ _ claim true quick
    intro z mem
    obtain ⟨p,hp,hz⟩ := List.mem_flatMap.mp mem
    exact project_sound v p true (hyp p hp) z hz
  · exact table_sound ps claim complete v hyp

/-- The fallback row after projecting the constant column followed by every
used source column in declaration order. -/
def matrix (width : Nat) : Matrix := [(-1) :: List.replicate width 0]
def route : Regenerate (Bool × Nat) where
  leaf := fun s g => if s = .direct ∧ g.1 = true then some [matrix g.2] else none
  tree := fun _ _ _ => none
  components := fun _ _ => none
  pruned := fun _ _ => none

def certificate (e : Expected) : Cert := ⟨e,.direct,[],[],[],[[1]],false⟩
/-- Check the unique Farkas witness for the constant contradiction. The
unprojected row has constant -1 and a zero coefficient at every variable. -/
def fallbackWitness (width : Nat) (rows : Matrix) (weights : Weights) : Bool :=
  rows == matrix width && weights == [1]

theorem fallback_row (width : Nat) (row : List HostMatrixSource.Coeff) (weights : Weights)
    (accepted : fallbackWitness width [row] weights = true) :
    row = (-1) :: List.replicate width 0 ∧ weights = [1] := by
  simpa [fallbackWitness,matrix] using accepted

def replayWith (backend : Matrix → Weights → Bool) (ps : List Form) (g : Form)
    (width : Nat) (e : Expected) (bytes : Bytes) :=
  accept EvidenceRead.read EvidenceWire.canonical route backend e (closes ps g,width) bytes

abbrev replay (ps : List Form) (g : Form) (width : Nat) (k : DirectAffineGoal.Kernel)
    (fuel : Nat) (e : Expected) (bytes : Bytes) :=
  replayWith (MixedReceipt.invoke k fuel) ps g width e bytes

theorem verifiedWith (backend : Matrix → Weights → Bool) (ps : List Form) (g : Form) (w : Nat)
    (e : Expected) (bytes : Bytes) (done : closes ps g = true)
    (base : e.base.length = 32) (goal : e.goal.length = 32)
    (fits : bytes.length ≤ EvidenceSource.byteLimit)
    (canonical : EvidenceWire.canonical (certificate e) = some bytes)
    (ran : backend (matrix w) [1] = true) : replayWith backend ps g w e bytes = some () := by
  have decoded := EvidenceRoundtrip.read_canonical (certificate e) bytes base goal canonical
  have pack : regen route (true,w) (certificate e) = some [matrix w] := rfl
  have same : EvidenceSource.identityFields.all (matchesField (certificate e).toExpected e) = true := by
    simp [certificate,EvidenceSource.identityFields,matchesField]
  simp only [replayWith,accept,decoded,done,guard,fits,if_true,pure,bind,Option.bind_some,same,canonical,
    beq_self_eq_true,pack]
  change guard (backend (matrix w) [1] && true = true) = some ()
  simp [guard]
  exact ran

theorem verified (ps : List Form) (g : Form) (w : Nat) (k : DirectAffineGoal.Kernel) (f : Nat)
    (e : Expected) (bytes : Bytes) (done : closes ps g = true)
    (base : e.base.length = 32) (goal : e.goal.length = 32)
    (fits : bytes.length ≤ EvidenceSource.byteLimit)
    (canonical : EvidenceWire.canonical (certificate e) = some bytes)
    (ran : MixedReceipt.invoke k f (matrix w) [1] = true) : replay ps g w k f e bytes = some () := verifiedWith _ ps g w e bytes done base goal fits canonical ran

theorem selected (g : Bool × Nat) (c : Cert) (ms : List Matrix) (h : regen route g c = some ms) :
    c.translation = .direct ∧ g.1 = true := by
  cases tag : EvidenceSource.kind c.translation <;> simp only [regen,tag,route,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  case tree => obtain ⟨_,_,_,_,_,_,bad⟩ := h; cases bad
  case pruned => obtain ⟨_,_,_,_,_,_,bad⟩ := h; cases bad
  case components => obtain ⟨_,_,_,_,_,bad,_⟩ := h; cases bad
  case leaf => obtain ⟨_,_,_,_,_,_,ok⟩ := h; split at ok <;> simp_all

theorem checkedWith (backend : Matrix → Weights → Bool) (ps : List Form) (g : Form) (w : Nat)
    (e : Expected) (bytes : Bytes) (ok : replayWith backend ps g w e bytes = some ())
    (v : Nat → Prop) (hyp : ∀ p ∈ ps, holds v p) : holds v g := by
  obtain ⟨_,_,h,_,_⟩ := EvidenceWire.serialized _ _ _ _ _ _ ok
  exact closes_sound ps g (selected _ _ _ h.regenerated).2 v hyp

theorem checked (ps : List Form) (g : Form) (w : Nat) (k : DirectAffineGoal.Kernel) (f : Nat)
    (e : Expected) (bytes : Bytes) (ok : replay ps g w k f e bytes = some ())
    (v : Nat → Prop) (hyp : ∀ p ∈ ps, holds v p) : holds v g := checkedWith _ ps g w e bytes ok v hyp

theorem refusedWith (backend : Matrix → Weights → Bool) (ps : List Form) (g : Form) (w : Nat)
    (e : Expected) (bytes : Bytes) (bad : closes ps g = false) : replayWith backend ps g w e bytes = none := by
  cases h : replayWith backend ps g w e bytes with
  | none => rfl
  | some u =>
    cases u
    obtain ⟨_,_,ok,_,_⟩ := EvidenceWire.serialized _ _ _ _ _ _ h
    have yes := (selected _ _ _ ok.regenerated).2
    simp [bad] at yes

theorem refused (ps : List Form) (g : Form) (w : Nat) (k : DirectAffineGoal.Kernel) (f : Nat)
    (e : Expected) (bytes : Bytes) (bad : closes ps g = false) : replay ps g w k f e bytes = none := refusedWith _ ps g w e bytes bad

theorem appendedWith (backend : Matrix → Weights → Bool) (ps : List Form) (g : Form) (w : Nat)
    (e : Expected) (bytes : Bytes) (ok : replayWith backend ps g w e bytes = some ()) :
    replayWith backend ps g w e (bytes ++ [32]) = none := by
  obtain ⟨c,_,h,_,_⟩ := EvidenceWire.serialized _ _ _ _ _ _ ok
  exact EvidenceRoundtrip.extended_rejected c bytes [32] (by simp) h.canonical _ _ _ _ _

theorem appended (ps : List Form) (g : Form) (w : Nat) (k : DirectAffineGoal.Kernel) (f : Nat)
    (e : Expected) (bytes : Bytes) (ok : replay ps g w k f e bytes = some ()) :
    replay ps g w k f e (bytes ++ [32]) = none := appendedWith _ ps g w e bytes ok

/-- The same bytes cannot certify a new goal digest, even when its premises
are inconsistent and the arithmetic backend would accept either matrix. -/
theorem changedGoalWith (backend : Matrix → Weights → Bool) (ps : List Form) (g : Form) (w : Nat)
    (e : Expected) (bytes : Bytes) (ok : replayWith backend ps g w e bytes = some ())
    (nextBackend : Matrix → Weights → Bool) (nextPs : List Form) (nextG : Form) (nextW : Nat)
    (next : Expected) (different : e.goal ≠ next.goal) :
    replayWith nextBackend nextPs nextG nextW next bytes = none := by
  cases h : replayWith nextBackend nextPs nextG nextW next bytes with
  | none => rfl
  | some u =>
    cases u
    obtain ⟨c,_,first,_,_⟩ := EvidenceWire.serialized _ _ _ _ _ _ ok
    obtain ⟨d,_,second,_,_⟩ := EvidenceWire.serialized _ _ _ _ _ _ h
    have eq : c = d := Option.some.inj (first.decoded.symm.trans second.decoded)
    subst d
    exact False.elim (different (congrArg Expected.goal (first.identity.symm.trans second.identity)))

end NativeProof.DirectClosureReceipt
