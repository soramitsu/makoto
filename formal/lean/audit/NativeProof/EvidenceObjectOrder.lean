import audit.NativeProof.EvidenceRoundtrip
import Init.Data.List.Sort.Lemmas

namespace NativeProof.EvidenceObjectOrder
open EvidenceReplay EvidenceWire EvidenceSource

inductive Key where
  | profile | base | id | goal | translation | components | cuts | steps | prepared | weights
  deriving DecidableEq

def name : Key → String
  | .profile => "profile" | .base => "base" | .id => "id" | .goal => "goal"
  | .translation => "translation" | .components => "components" | .cuts => "cuts"
  | .steps => "steps" | .prepared => "prepared" | .weights => "weights"

/-- The writer compares UTF-8 byte slices before looking up each member. -/
def bytesLE (a b : Key) : Bool := decide ((name a).toUTF8.data.toList ≤ (name b).toUTF8.data.toList)

private def index : Key → Nat
  | .base => 0 | .components => 1 | .cuts => 2 | .goal => 3 | .id => 4 | .prepared => 5 | .profile => 6
  | .steps => 7 | .translation => 8 | .weights => 9

private theorem index_order (a b : Key) : bytesLE a b = decide (index a ≤ index b) := by
  cases a <;> cases b <;> decide

private theorem antisymm (a b : Key) (h : bytesLE a b) (other : bytesLE b a) : a = b := by
  have same := Nat.le_antisymm (by simpa [index_order] using h : index a ≤ index b)
    (by simpa [index_order] using other : index b ≤ index a)
  cases a <;> cases b <;> first | rfl | contradiction

private theorem sorted (ks : List Key) : (ks.mergeSort bytesLE).Pairwise (fun a b => bytesLE a b = true) := by
  apply List.pairwise_mergeSort (le := bytesLE)
  · intro a b c h l
    simp only [index_order,decide_eq_true_eq] at h l ⊢
    exact Nat.le_trans h l
  · intro a b
    simpa [index_order] using Nat.le_total (index a) (index b)

def present (c : Cert) : Key → Bool
  | .components => !c.parts.isEmpty | .cuts => !c.cuts.isEmpty | .steps => !c.steps.isEmpty
  | .prepared => c.prepared
  | _ => true

def visible (c : Cert) := ([.profile,.base,.id,.goal,.translation,.components,.cuts,.steps,.prepared,.weights] : List Key).filter (present c)
def ordered (c : Cert) := ([.base,.components,.cuts,.goal,.id,.prepared,.profile,.steps,.translation,.weights] : List Key).filter (present c)

/-- A map implementation may enumerate its fields in any order. The same
three empty optional arrays and false preparation flag are omitted irrespective of that enumeration. -/
theorem sorted_keys (c : Cert) (ks : List Key) (fields : ks.Perm (visible c)) :
    ks.mergeSort bytesLE = ordered c := by
  have perm : (visible c).Perm (ordered c) := by
    apply List.Perm.filter
    decide
  have sort : (ordered c).Pairwise (fun a b => bytesLE a b = true) := by
    apply List.Pairwise.filter
    decide
  exact List.Perm.eq_of_pairwise (fun a b _ _ => antisymm a b) (sorted ks) sort
    ((List.mergeSort_perm _ _).trans (fields.trans perm))

def memberValue (c : Cert) : Key → String
  | .profile => quoted c.profile | .base => hashString c.base | .goal => hashString c.goal
  | .id => quoted c.id | .translation => quoted (selectorName c.translation)
  | .components => array (c.parts.map (fun t => quoted (selectorName t)))
  | .cuts => array (c.cuts.map (fun n => toString n.toNat))
  | .prepared => if c.prepared then "true" else "false"
  | .steps => array (c.steps.map stepJSON)
  | .weights => array (c.weights.map (fun r => array (r.map fun w => toString w.toNat)))

private def members (c : Cert) (ks : List Key) := ks.map fun k => member (name k) (memberValue c k)

/-- The resulting canonical object agrees byte for byte with the certificate
encoder used in the independent decoder and replay theorem. Ordered row,
selector, cut and derivation-step payloads are carried unchanged by the sort. -/
theorem object_bytes (c : Cert) (ks : List Key) (keys : ks.Perm (visible c)) :
    (obj (members c (ks.mergeSort bytesLE))).toUTF8.toList = render c := by
  rw [sorted_keys _ _ keys]
  cases a : c.parts.isEmpty <;> cases b : c.cuts.isEmpty <;> cases d : c.steps.isEmpty <;>
    cases flag : c.prepared <;> simp [members,ordered,present,a,b,d,flag,render,EvidenceWire.optional,name,memberValue]

end NativeProof.EvidenceObjectOrder
