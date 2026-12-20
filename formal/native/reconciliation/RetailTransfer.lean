import RetailPacket

/-! Recover the descriptor order, transfer direction, event count and
every byte in an accepted runner packet. The indices below describe
monitor tags. The guarded semantics conservatively checks descriptors
per byte and does not predict a physical transaction count. -/
namespace NiuePay.RetailTransfer
open RetailDecode (Effect Transfer)
open RetailBytes (request)
open RetailRunner (little octet dataMatches)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

private abbrev Flag := MProd (Option Bool) PUnit
private abbrev Cursor := MProd (Option Bool) Nat

private def walk (b : ByteArray) (pos root : Nat) (js : List Nat) : Flag :=
  Id.run <| forIn js (⟨none,PUnit.unit⟩ : Flag) fun j _ =>
    if octet b (pos+j) != root+7-j then pure (.done ⟨some false,PUnit.unit⟩)
    else pure (.yield ⟨none,PUnit.unit⟩)

private theorem walked (b : ByteArray) (pos root : Nat) (js : List Nat) :
    (walk b pos root js).fst =
      (if js.all (fun j => octet b (pos+j) == root+7-j) then none else some false) := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    unfold walk at ih ⊢
    rw [List.forIn_cons,List.all_cons]
    by_cases h : octet b (pos+j) = root+7-j
    · simp only [h,bne_self_eq_false,Bool.false_eq_true,↓reduceIte,beq_self_eq_true,
        Bool.true_and]
      exact ih
    · have eq : (octet b (pos+j) == root+7-j) = false := by simpa using h
      simp only [eq,bne, Bool.not_false,if_true,Bool.false_and]
      rfl

private def payload (b : ByteArray) (p events : Nat) (t : Transfer) (i pos : Nat) :
    ForInStep Cursor :=
  if octet b pos != 128+i then .done ⟨some false,pos⟩
  else
    let req := request t i
    let a := p+events+9*i
    if little b a 8 != req.address || octet b (a+8) != req.value.toNat then
      .done ⟨some false,pos+1⟩
    else .yield ⟨none,pos+1⟩

def root (t : Transfer) (i : Nat) := ((t.address+i) >>> 30) * 8

private def tag (b : ByteArray) (p events : Nat) (t : Transfer)
    (i : Nat) (cursor : Cursor) : Id (ForInStep Cursor) :=
  let pos := cursor.snd
  if i % t.unitBytes == 0 then
    match (walk b pos (root t i) (List.range 8)).fst with
    | none => pure (payload b p events t i (pos+8))
    | some flag => pure (.done ⟨some flag,pos⟩)
  else pure (payload b p events t i pos)

private def scan (b : ByteArray) (p events : Nat) (t : Transfer) (pos : Nat) (is : List Nat) :=
  let r := Id.run <| forIn is (⟨none,pos⟩ : Cursor) (tag b p events t)
  match r.fst with
  | none => r.snd == p+events
  | some flag => flag

private def initial (b : ByteArray) (p : Nat) :=
  little b p 8 != 0x2021222324252627 || little b (p+8) 4 != 0x00010203

private def invalid (t : Transfer) (events count direction : Nat) :=
  count != t.bytes || direction != t.store.toNat || t.unitBytes == 0 ||
    count % t.unitBytes != 0 || events != 12 + count + 8*(count/t.unitBytes)

private theorem unpack (b : ByteArray) (p events count direction : Nat) (t : Transfer) :
    dataMatches b p events (some t) count direction =
      if initial b p then false
      else if invalid t events count direction then false
      else scan b p events t (p+12) (List.range count) := by
  simp only [dataMatches, Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size,
    Nat.sub_zero,Nat.add_sub_cancel,Nat.div_one,← List.range_eq_range']
  rfl

def Header (b : ByteArray) (p : Nat) : Prop :=
  little b p 8 = 0x2021222324252627 ∧ little b (p+8) 4 = 0x00010203

def Byte (b : ByteArray) (p events : Nat) (t : Transfer) (i : Nat) : Prop :=
  let req := request t i
  let a := p+events+9*i
  little b a 8 = req.address ∧ octet b (a+8) = req.value.toNat

def Walk (b : ByteArray) (pos : Nat) (t : Transfer) (i : Nat) : Prop :=
  ∀ j, j < 8 → octet b (pos+j) = root t i + 7 - j

/-- Exact cursor movement and every tag, including the eight descriptor
indices in descending byte order at the beginning of each unit. -/
def Tags (b : ByteArray) (p events : Nat) (t : Transfer) : Nat → List Nat → Prop
  | pos, [] => pos = p + events
  | pos, i::is =>
    let start := i % t.unitBytes = 0
    let addr := if start then pos+8 else pos
    (start → Walk b pos t i) ∧ octet b addr = 128+i ∧ Byte b p events t i ∧
      Tags b p events t (addr+1) is

private def resume (b : ByteArray) (p events : Nat) (t : Transfer) (is : List Nat)
    (e : ForInStep Cursor) :=
  let r := match e with
    | .done c => c
    | .yield c => Id.run <| forIn is c (tag b p events t)
  match r.fst with
  | none => r.snd == p+events
  | some flag => flag

private theorem resumePayload (b : ByteArray) (p events : Nat) (t : Transfer)
    (is : List Nat) (i pos : Nat) :
    resume b p events t is (payload b p events t i pos) = true ↔
      octet b pos = 128+i ∧ Byte b p events t i ∧
        scan b p events t (pos+1) is = true := by
  unfold payload
  split
  next bad =>
    have neq : octet b pos ≠ 128+i := by simpa using bad
    exact ⟨fun h => (by cases h),fun h => False.elim (neq h.1)⟩
  next good =>
    have eq : octet b pos = 128+i := by simpa using good
    dsimp only
    split
    next bad =>
      have no : ¬Byte b p events t i := by
        rintro ⟨first,second⟩
        simp [first,second] at bad
      exact ⟨fun h => (by cases h),fun h => False.elim (no h.2.1)⟩
    next fine =>
      have yes : Byte b p events t i := by simpa [Byte] using fine
      rw [and_iff_right eq,and_iff_right yes]
      rfl

private theorem advance (b : ByteArray) (p events : Nat) (t : Transfer)
    (pos i : Nat) (is : List Nat) :
    scan b p events t pos (i::is) =
      resume b p events t is (Id.run (tag b p events t i ⟨none,pos⟩)) := by
  unfold scan
  rw [List.forIn_cons]
  generalize tag b p events t i ⟨none,pos⟩ = z
  cases z <;> rfl

private theorem scanned (b : ByteArray) (p events : Nat) (t : Transfer)
    (pos : Nat) (is : List Nat) :
    scan b p events t pos is = true ↔ Tags b p events t pos is := by
  induction is generalizing pos with
  | nil =>
    change (pos == p + events) = true ↔ pos = p + events
    simp
  | cons i is ih =>
    rw [advance,Tags]
    dsimp only [tag]
    have walkOk : ((List.range 8).all (fun j => octet b (pos+j) == root t i + 7 - j)) =
        true ↔ Walk b pos t i := by simp [List.all_eq_true,Walk]
    by_cases start : i % t.unitBytes = 0
    · simp only [start,beq_self_eq_true,if_true,true_implies,walked]
      by_cases ok : ((List.range 8).all (fun j => octet b (pos+j) == root t i + 7 - j)) = true
      · rw [if_pos ok,and_iff_right (walkOk.mp ok),← ih]
        exact resumePayload _ _ _ _ _ _ _
      · rw [if_neg ok]
        exact ⟨fun h => (by cases h),fun h => False.elim (ok (walkOk.mpr h.1))⟩
    · have no : (i % t.unitBytes == 0) = false := by simpa using start
      simp only [start,no,Bool.false_eq_true,↓reduceIte,false_implies,true_and]
      rw [← ih]
      exact resumePayload _ _ _ _ _ _ _

variable {b : ByteArray} {p events count direction : Nat} {t : Transfer}

theorem empty : dataMatches b p events none count direction = true ↔
    Header b p ∧ events = 12 ∧ count = 0 ∧ direction = 0 := by
  change (if initial b p then false else events == 12 && count == 0 && direction == 0) =
    true ↔ _
  simp [initial,Header,and_assoc]

theorem transfer : dataMatches b p events (some t) count direction = true ↔
    Header b p ∧ count = t.bytes ∧ direction = t.store.toNat ∧ t.unitBytes ≠ 0 ∧
      count % t.unitBytes = 0 ∧ events = 12 + count + 8*(count/t.unitBytes) ∧
      Tags b p events t (p+12) (List.range count) := by
  rw [unpack]
  simp [initial,invalid,Header,scanned,and_assoc]

variable {is : List Nat} {pos i : Nat}

def addr (t : Transfer) (i pos : Nat) := if i % t.unitBytes = 0 then pos+8 else pos

theorem bound (h : Tags b p events t pos is) : pos ≤ p + events := by
  induction is generalizing pos with
  | nil => exact Nat.le_of_eq h
  | cons i is ih =>
    have next : addr t i pos + 1 ≤ p + events := ih h.2.2.2
    unfold addr at next
    split at next <;> omega

theorem access (h : Tags b p events t pos is) (member : i ∈ is) :
    Byte b p events t i ∧ ∃ q, pos ≤ q ∧
      (i % t.unitBytes = 0 → Walk b q t i) ∧
      addr t i q < p+events ∧ octet b (addr t i q) = 128+i := by
  induction is generalizing pos with
  | nil => cases member
  | cons j is ih =>
    rw [Tags] at h
    obtain ⟨walk,value,byte,tail⟩ := h
    obtain rfl | rest := List.mem_cons.mp member
    · exact ⟨byte,pos,Nat.le_refl _,walk,bound tail,value⟩
    obtain ⟨read,q,lo,test,hi,tag⟩ := ih tail rest
    refine ⟨read,q,?_,test,hi,tag⟩
    split at lo <;> omega

variable {s u : RetailRunner.State} {idx w : Nat} {e : Effect}

theorem header (h : RetailPacket.Valid b s u idx w e) : Header b (s.pos+16) := by
  have data := h.data
  cases eq : e.data with
  | none => rw [eq] at data; exact (empty.mp data).1
  | some t => rw [eq] at data; exact (transfer.mp data).1

/-- The actual monitor must have supplied the checked byte at the
predicted effective address, in bounds within the current packet. -/
theorem packet (h : RetailPacket.Valid b s u idx w e) (data : e.data = some t)
    (hi : i < t.bytes) :
    let p := s.pos+16
    let events := octet b (s.pos+12)
    octet b (s.pos+14) = t.store.toNat ∧
    p+events+9*i+9 ≤ u.pos ∧ u.pos ≤ b.size ∧
    Byte b p events t i ∧ ∃ q, p+12 ≤ q ∧
      (i % t.unitBytes = 0 → Walk b q t i) ∧
      addr t i q < p+events ∧ octet b (addr t i q) = 128+i := by
  have checked := h.data
  rw [data] at checked
  obtain ⟨_,count,dir,_,_,_,tags⟩ := transfer.mp checked
  have member : i ∈ List.range (octet b (s.pos+13)) := List.mem_range.mpr (by omega)
  refine ⟨dir,?_,h.limit,access tags member⟩
  have length := h.length
  unfold RetailPacket.first at length
  omega

#print axioms empty
#print axioms transfer
#print axioms bound
#print axioms access
#print axioms header
#print axioms packet
end NiuePay.RetailTransfer
