import audit.NativeProof.SerdeCertificateSource

namespace NativeProof.SerdeCertificate
open EvidenceSource EvidenceReplay EvidenceObjectOrder SerdeValueWriter SerdeCertificateSource

private theorem selectors (s : Selector) : selector s = selectorName s := by cases s <;> rfl

private theorem unsigned (n : Nat) (h : n < 9223372036854775808) : render (d+1) (uint n) = some (toString n) := by
  simp [render,uint,decimal,h]

private theorem signed (z : Int) (lo : -(9223372036854775808 : Int) ≤ z) (hi : z < 9223372036854775808) :
    render (d+1) (sint z) = some (toString z) := by
  cases z with
  | ofNat n =>
    change (n : Int) < 9223372036854775808 at hi
    exact unsigned n (by omega)
  | negSucc n => simp [sint,render,decimal,lo]

private theorem u16 (w : BitVec 16) : w.toNat < 9223372036854775808 := Nat.lt_trans w.isLt (by decide)
private theorem i16lo (w : BitVec 16) : -(9223372036854775808 : Int) ≤ w.toInt := by
  have bound := BitVec.le_toInt w
  change -32768 ≤ w.toInt at bound
  omega
private theorem i16hi (w : BitVec 16) : w.toInt < 9223372036854775808 := by
  have bound := BitVec.toInt_lt (x := w)
  change w.toInt < 32768 at bound
  omega

private theorem singleton (k : String) (v : Value) (text : String) (h : render d v = some text) :
    render (d+1) (.object [(k,v)]) = some (EvidenceWire.obj [EvidenceWire.member k text]) := by
  simp [render,keys,fetch,List.mapM_cons,h]

private theorem steps (s : Step) : render 3 (stepValue s) = some (EvidenceWire.stepJSON s) := by
  cases s <;> first | rfl | skip
  case «by» sel =>
    apply singleton
    simp [render,selectors]
  case specialize a b =>
    apply singleton
    change (List.mapM (render 1) [uint a.toNat,uint b.toNat]).map _ = _
    rw [List.mapM_cons,unsigned _ (u16 a),List.mapM_cons,unsigned _ (u16 b)]
    rfl
  case «exists» w =>
    apply singleton
    exact signed w.toInt (i16lo w) (i16hi w)
  all_goals
    apply singleton
    exact unsigned _ (u16 _)

private theorem mapped (f : α → Value) (spelling : α → String) (xs : List α)
    (good : ∀ x ∈ xs, render d (f x) = some (spelling x)) :
    (xs.map f).mapM (render d) = some (xs.map spelling) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.mapM_cons]
    rw [good x (by simp),ih (fun x hx => good x (by simp [hx]))]
    rfl

abbrev ValidWeights (c : Cert) := c.weights.all (fun r => r.all (fun w => w.toNat < 9223372036854775808)) = true

private theorem row (xs : Weights) : ((xs.map (fun w => uint w.toNat)).mapM (render 2)) =
    if xs.all (fun w => w.toNat < 9223372036854775808) then some (xs.map fun w => toString w.toNat) else none := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.mapM_cons,ih,List.all_cons]
    by_cases h : x.toNat < 9223372036854775808 <;> cases tail : xs.all (fun w => w.toNat < 9223372036854775808) <;>
      simp [render,uint,decimal,h]

private theorem matrix (rs : List Weights) :
    (rs.map (fun xs => Value.array (xs.map (fun w => uint w.toNat)))).mapM (render 3) =
    if rs.all (fun r => r.all (fun w => w.toNat < 9223372036854775808)) then
      some (rs.map (fun r => EvidenceWire.array (r.map (fun w => toString w.toNat)))) else none := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.map_cons,List.mapM_cons,ih,List.all_cons]
    rw [show render 3 (.array (r.map (fun w => uint w.toNat))) =
      ((r.map (fun w => uint w.toNat)).mapM (render 2)).map EvidenceWire.array from rfl,row]
    cases rowFits : r.all (fun w => w.toNat < 9223372036854775808) <;>
      cases restFits : rs.all (fun r => r.all (fun w => w.toNat < 9223372036854775808)) <;> rfl

private theorem field (c : Cert) (k : Key) :
    render 4 (fieldValue c k) =
      if k == Key.weights && !(c.weights.all (fun r => r.all (fun w => w.toNat < 9223372036854775808)))
      then none else some (memberValue c k) := by
  cases k
  case profile => rfl
  case base => rfl
  case id => rfl
  case goal => rfl
  case prepared => rfl
  case translation => simp [fieldValue,render,memberValue,selectors]
  case components =>
    rw [fieldValue,render]
    rw [mapped (d := 3) (fun s => .string (selector s)) (fun s => EvidenceWire.quoted (selectorName s)) c.parts
      (by intro x _; simp [render,selectors])]
    rfl
  case cuts =>
    rw [fieldValue,render]
    rw [mapped (d := 3) (fun w : BitVec 32 => uint w.toNat) (fun w => toString w.toNat) c.cuts (by
      intro x _; exact unsigned _ (Nat.lt_trans x.isLt (by decide)))]
    rfl
  case steps =>
    rw [fieldValue,render]
    rw [mapped (d := 3) stepValue EvidenceWire.stepJSON c.steps (fun s _ => steps s)]
    rfl
  case weights =>
    change ((c.weights.map (fun xs => Value.array (xs.map (fun w => uint w.toNat)))).mapM (render 3)).map EvidenceWire.array = _
    rw [matrix]
    cases ok : c.weights.all (fun r => r.all (fun w => w.toNat < 9223372036854775808)) <;> rfl

private theorem key_names (a b : Key) : name a = name b ↔ a = b := by
  cases a <;> cases b <;> decide

private theorem field_keys (c : Cert) : structKeys c = visible c := by
  cases p : c.parts.isEmpty <;> cases z : c.cuts.isEmpty <;> cases s : c.steps.isEmpty <;>
    cases flag : c.prepared <;> simp [structKeys,visible,present,p,z,s,flag]

private def pairs (c : Cert) (ks : List Key) := ks.map fun k => (name k,fieldValue c k)

private theorem lookup (c : Cert) (ks : List Key) (k : Key) (mem : k ∈ ks) :
    fetch (pairs c ks) (name k) = some (fieldValue c k) := by
  induction ks with
  | nil => cases mem
  | cons j ks ih =>
    by_cases same : j = k
    · subst j; simp [fetch,pairs]
    · have next := ih ((List.mem_cons.mp mem).resolve_left (Ne.symm same))
      have apart : name k ≠ name j := fun h => same ((key_names _ _).mp h).symm
      have test : (name k == name j) = false := beq_eq_false_iff_ne.mpr apart
      simpa [fetch,pairs,List.lookup,test] using next

private theorem sorted_names (c : Cert) (ks : List Key) :
    keys (pairs c ks) = (ks.mergeSort bytesLE).map name := by
  unfold keys pairs
  rw [List.map_map]
  exact (List.map_mergeSort (l := ks) (f := name) (fun _ _ _ _ => rfl)).symm

private theorem map_success (xs : List α) (f : α → Option β) (val : α → β)
    (ok : ∀ x ∈ xs, f x = some (val x)) : xs.mapM f = some (xs.map val) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.mapM_cons,ok x (by simp),ih (fun a ha => ok a (by simp [ha]))]
    rfl

private theorem map_failure (xs : List α) (f : α → Option β) (x : α)
    (atX : x ∈ xs) (bad : f x = none) : xs.mapM f = none := by
  induction xs with
  | nil => cases atX
  | cons h t ih =>
    rcases List.mem_cons.mp atX with eq | later
    · subst h; simp [List.mapM_cons,bad]
    · rw [List.mapM_cons,ih later]
      cases f h <;> rfl

private def memberText (c : Cert) (k : Key) := EvidenceWire.member (name k) (memberValue c k)

private def entry (fs : List (String × Value)) (k : String) : Option String := do
  let v ← fetch fs k
  let text ← render 4 v
  return EvidenceWire.member k text

private theorem object_render (c : Cert) (ks : List Key) (perm : ks.Perm (visible c)) :
    render 5 (.object (pairs c ks)) =
      if ValidWeights c then some (EvidenceWire.obj ((ks.mergeSort bytesLE).map (memberText c))) else none := by
  change ((keys (pairs c ks)).mapM (entry (pairs c ks))).map EvidenceWire.obj = _
  rw [sorted_names,List.mapM_map]
  have permSort := List.mergeSort_perm ks bytesLE
  by_cases valid : ValidWeights c
  · rw [if_pos valid]
    rw [map_success (ks.mergeSort bytesLE) _ (memberText c)]
    · rfl
    · intro k hk
      have present := permSort.mem_iff.mp hk
      change entry _ (name k) = _
      unfold entry
      rw [lookup _ _ _ present]
      change (render 4 (fieldValue c k)).bind _ = _
      rw [field,show c.weights.all (fun r => r.all (fun w => w.toNat < 9223372036854775808)) = true from valid]
      simp [memberText]
  · rw [if_neg valid]
    have hasWeight : Key.weights ∈ visible c := by simp [visible,present]
    have mem := perm.mem_iff.mpr hasWeight
    have refused : entry (pairs c ks) (name .weights) = none := by
      unfold entry
      rw [lookup _ _ _ mem]
      simp [field,ValidWeights] at valid ⊢
      exact valid
    rw [map_failure _ _ Key.weights (permSort.mem_iff.mpr mem) refused]
    rfl

/-- Represent any order in which a JSON map enumerates the serde struct's actual
keys. Values are looked up by UTF-8 key after sorting. -/
def encodeOrder (c : Cert) (ks : List Key) : Option Bytes := do
  let text ← write 5 (.object (pairs c ks)) ""
  let bytes := text.toUTF8.toList
  guard (bytes.length ≤ byteLimit)
  return bytes

theorem all_orders (c : Cert) (ks : List Key) (perm : ks.Perm (structKeys c)) :
    encodeOrder c ks = EvidenceWire.canonical c := by
  rw [field_keys] at perm
  unfold encodeOrder
  rw [writer,object_render c ks perm]
  by_cases good : ValidWeights c
  · rw [if_pos good]
    have bytes := object_bytes c ks perm
    change (EvidenceWire.obj ((ks.mergeSort bytesLE).map (memberText c))).toUTF8.toList = EvidenceWire.render c at bytes
    change c.weights.all (fun r => r.all (fun w => w.toNat < 2^63)) = true at good
    change (EvidenceWire.obj ((ks.mergeSort bytesLE).map (memberText c))).toByteArray.toList = EvidenceWire.render c at bytes
    simp [EvidenceWire.canonical,good,bytes,guard]
  · rw [if_neg good]
    change ¬ c.weights.all (fun r => r.all (fun w => w.toNat < 2^63)) = true at good
    simp [EvidenceWire.canonical,good,guard]
    rfl

/-- A typed certificate starts from the actual nine-field serializer description.
The only size restrictions are those enforced by the canonical writer. -/
def encode (c : Cert) : Option Bytes := do
  let text ← write 5 (.object (members c)) ""
  let bytes := text.toUTF8.toList
  guard (bytes.length ≤ byteLimit)
  return bytes

theorem canonical (c : Cert) : encode c = EvidenceWire.canonical c :=
  all_orders c _ (List.Perm.refl _)

theorem decoded (c : Cert) (bytes : Bytes) (base : c.base.length = 32) (goal : c.goal.length = 32)
    (ok : encode c = some bytes) : EvidenceRead.read bytes = some c :=
  EvidenceRoundtrip.read_canonical c bytes base goal ((canonical c).symm.trans ok)

end NativeProof.SerdeCertificate
