import audit.NativeProof.EvidenceSource
import audit.NativeProof.HostMatrix

namespace NativeProof.EvidenceReplay
open EvidenceSource HostMatrixSource

abbrev Bytes := List UInt8
abbrev Matrix := List (List Coeff)
abbrev Weights := List Weight

structure Expected where
  profile : String
  base : Bytes
  id : String
  goal : Bytes
  deriving DecidableEq

structure Cert extends Expected where
  translation : Selector
  parts : List Selector
  cuts : List (BitVec 32)
  steps : List Step
  weights : List Weights
  prepared : Bool := false

/-- Model each fallible verifier operation by its successful return.
Neither the certificate nor the decoder can provide the goal or definitions. -/
structure Regenerate (G : Type) where
  tree : G → List Step → Nat → Option (List Matrix)
  pruned : G → List (BitVec 32) → Option (List Matrix)
  components : Selector → G → Option (List G)
  leaf : Selector → G → Option (List Matrix)

def matchesField (a b : Expected) : Field → Bool
  | .profile => a.profile == b.profile
  | .base => a.base == b.base
  | .id => a.id == b.id
  | .goal => a.goal == b.goal

/-- Extend the mutable branch vector in program order. An error stops the
loop, even after a previously checked component. -/
def extend (leaf : Selector → G → Option (List Matrix)) (budget : Nat) :
    List (G × Selector) → List Matrix → Option (List Matrix)
  | [], acc => some acc
  | (g,s)::tail, acc => do
    let p ← leaf s g
    let next := acc ++ p
    guard (next.length ≤ budget)
    extend leaf budget tail next

def regen (R : Regenerate G) (g : G) (c : Cert) : Option (List Matrix) := do
  guard (kind c.translation == .pruned || c.cuts.isEmpty)
  guard (kind c.translation == .tree || c.steps.isEmpty)
  match kind c.translation with
  | .tree =>
    guard c.parts.isEmpty
    R.tree g c.steps c.weights.length
  | .pruned =>
    guard (c.parts.isEmpty && !c.cuts.isEmpty)
    R.pruned g c.cuts
  | .components =>
    let goals ← R.components c.translation g
    guard (goals.length == c.parts.length)
    extend R.leaf c.weights.length (goals.zip c.parts) []
  | .leaf =>
    guard c.parts.isEmpty
    R.leaf c.translation g

/-- The successful branch of Rust's bool-or-error check. A false verdict
and an interpreter error both prevent acceptance. -/
def accept (read : Bytes → Option Cert) (encode : Cert → Option Bytes)
    (R : Regenerate G) (kernel : Matrix → Weights → Bool) (e : Expected) (g : G) (bytes : Bytes) :
    Option Unit := do
  guard (bytes.length ≤ byteLimit)
  let c ← read bytes
  guard (identityFields.all (matchesField c.toExpected e))
  let canonical ← encode c
  guard (canonical == bytes)
  let bs ← regen R g c
  guard (!bs.isEmpty && bs.length == c.weights.length)
  guard ((bs.zip c.weights).all (fun (b,w) => kernel b w))

theorem identity_exact (c e : Expected)
    (same : identityFields.all (matchesField c e) = true) : c = e := by
  cases c
  cases e
  simp [identityFields,matchesField] at same
  obtain ⟨rfl,rfl,rfl,rfl⟩ := same
  rfl

theorem components_complete (leaf : Selector → G → Option (List Matrix)) (n : Nat)
    (ps : List (G × Selector)) (acc out : List Matrix)
    (ok : extend leaf n ps acc = some out) :
    ∃ parts : List (List Matrix), ps.mapM (fun (g,s) => leaf s g) = some parts ∧
      out = acc ++ parts.flatten := by
  induction ps generalizing acc with
  | nil => cases ok; exact ⟨[],rfl,by simp⟩
  | cons p ps ih =>
    obtain ⟨g,s⟩ := p
    simp only [extend,bind,Option.bind_eq_some_iff] at ok
    obtain ⟨first,hfirst,_,_,rest⟩ := ok
    obtain ⟨parts,hparts,rfl⟩ := ih _ rest
    exact ⟨first::parts, by simp [List.mapM_cons,hfirst,hparts], by simp [List.append_assoc]⟩

/-- A composite path regenerates the exact list of subgoals. Zipping never
drops a trailing subgoal or a component selector, and every leaf is called
on the subgoal at the same position. -/
theorem component_plan (R : Regenerate G) (g : G) (c : Cert) (bs : List Matrix)
    (route : kind c.translation = .components) (ok : regen R g c = some bs) :
    ∃ goals parts, R.components c.translation g = some goals ∧
      goals.length = c.parts.length ∧
      (goals.zip c.parts).mapM (fun (sub,s) => R.leaf s sub) = some parts ∧ bs = parts.flatten := by
  simp only [regen,route,bind,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,_,_,goals,source,_,count,whole⟩ := ok
  obtain ⟨parts,leaves,shape⟩ := components_complete _ _ _ _ _ whole
  exact ⟨goals,parts,source,by simpa [guard] using count,leaves,by simpa using shape⟩

structure Accepted (read : Bytes → Option Cert) (encode : Cert → Option Bytes)
    (R : Regenerate G) (kernel : Matrix → Weights → Bool) (e : Expected) (g : G) (bytes : Bytes)
    (c : Cert) (bs : List Matrix) : Prop where
  size : bytes.length ≤ byteLimit
  decoded : read bytes = some c
  identity : c.toExpected = e
  canonical : encode c = some bytes
  regenerated : regen R g c = some bs
  nonempty : bs ≠ []
  count : bs.length = c.weights.length
  every : ∀ b w, (b,w) ∈ bs.zip c.weights → kernel b w = true

/-- Quantifying over any parser, including a faulty one, removes a parser
soundness assumption from the binding and arithmetic coverage results. -/
theorem accepted (read : Bytes → Option Cert) (encode : Cert → Option Bytes)
    (R : Regenerate G) (kernel : Matrix → Weights → Bool) (e : Expected) (g : G) (bytes : Bytes)
    (ok : accept read encode R kernel e g bytes = some ()) :
    ∃ c bs, Accepted read encode R kernel e g bytes c bs := by
  simp only [accept,bind,Option.bind_eq_some_iff] at ok
  obtain ⟨_,size,c,decoded,_,identity,canonical,enc,_,same,bs,regenerated,_,shape,all⟩ := ok
  simp [guard] at size identity same shape all
  subst canonical
  exact ⟨c,bs,⟨size,decoded,identity_exact _ _ (List.all_eq_true.mpr identity),enc,regenerated,shape.1,shape.2,
    fun b w h => all b w h⟩⟩

/-- Every regenerated branch is unsatisfiable if each successful arithmetic
call is sound for its arguments. Production matrix correspondence is proved
in HostMatrix.signed. This theorem does not assume a particular JSON parser. -/
theorem refutes_all (read : Bytes → Option Cert) (encode : Cert → Option Bytes)
    (R : Regenerate G) (kernel : Matrix → Weights → Bool) (e : Expected) (g : G) (bytes : Bytes)
    (ok : accept read encode R kernel e g bytes = some ())
    (P : Matrix → Prop) (sound : ∀ b w, kernel b w = true → P b) :
    ∃ c bs, Accepted read encode R kernel e g bytes c bs ∧ ∀ b ∈ bs, P b := by
  obtain ⟨c,bs,h⟩ := accepted _ _ _ _ _ _ _ ok
  refine ⟨c,bs,h,?_⟩
  intro b hb
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hb
  have hw : i < c.weights.length := h.count ▸ hi
  have loc : i < (bs.zip c.weights).length := by rw [List.length_zip]; omega
  exact sound _ c.weights[i] (h.every _ _ (List.mem_iff_getElem.mpr ⟨i,loc,by simp⟩))

end NativeProof.EvidenceReplay
