import HostRequest

/-! The argument positions are checked against the full formal table.
    No H4 observations read the caller's output buffer or an unused tail.
    The dispatcher expects the caller to check the scalar ranges. -/
namespace Makoto.S1.HostLive
open Schema
set_option autoImplicit false
set_option maxHeartbeats 2800000

variable {op : HostOp} {xs ys : List Actual} {i : Nat} {ty : IntTy}

def Source.index : Source → Nat
  | .whole i | .prefixOf i | .value i _ => i

def Source.formal : Source → ParamMode × Schema.Ty
  | .whole _ | .prefixOf _ => (.Ref,.Slice (.Int .U8))
  | .value _ t => (.Value,.Int t)

/-- Every H4 input is observed once and in formal order. The single
    writable output is last and has no projection. Other operations
    have no H4 argument tuple. -/
theorem layout (op : HostOp) :
    if Host.deterministic (Host.shape (HostDispatch.record op)).window then
      (sources op).map Source.index = List.range (sources op).length ∧
      (sources op).map Source.formal ++ [(.RefMut,.Slice (.Int .U8))] = HostSignatures.params op
    else sources op = [] := by
  cases op <;> decide +kernel

/-- The following word counts the preceding shared input. Keep that
    count as a separate scalar, including when the prefix is clipped. -/
def Source.correct (op : HostOp) (s : Source) : Prop :=
  (HostSignatures.params op)[s.index]? = some s.formal ∧
    match s with
    | .whole j => (HostSignatures.params op)[j+1]? ≠ some (.Value,.Int .Usize)
    | .prefixOf j => (HostSignatures.params op)[j+1]? = some (.Value,.Int .Usize) ∧
        (sources op)[j+1]? = some (.value (j+1) .Usize)
    | .value _ t => t = .Usize ∨ t = .U32

private instance (op : HostOp) (s : Source) : Decidable (s.correct op) := by
  unfold Source.correct
  cases s <;> infer_instance

theorem sourceSlots (op : HostOp) : ∀ s ∈ sources op, s.correct op := by
  cases op <;> decide +kernel

theorem wordSlots (op : HostOp) :
    ∀ j ∈ (startIndex op).toList ++ (countIndex op).toList,
      (HostSignatures.params op)[j]? = some (.Value,.Int .Usize) := by
  cases op <;> decide +kernel

private theorem scalarSlot (typed : xs.map Actual.param = HostSignatures.params op)
    (slot : (HostSignatures.params op)[i]? = some (.Value,.Int ty)) :
    ∃ z, xs[i]? = some (.scalar ty z) ∧ scalarAt xs ty i = z := by
  rw [← typed,List.getElem?_map] at slot
  obtain ⟨a,at',eq⟩ := Option.map_eq_some_iff.mp slot
  cases a <;> simp [Actual.param] at eq
  subst eq
  exact ⟨_,at',by simp [scalarAt,at']⟩

private theorem bytesSlot (typed : xs.map Actual.param = HostSignatures.params op)
    (slot : (HostSignatures.params op)[i]? = some (.Ref,.Slice (.Int .U8))) :
    ∃ bs, xs[i]? = some (.shared bs) ∧ sharedAt xs i = bs := by
  rw [← typed,List.getElem?_map] at slot
  obtain ⟨a,at',eq⟩ := Option.map_eq_some_iff.mp slot
  cases a <;> simp [Actual.param] at eq
  exact ⟨_,at',by simp [sharedAt,at']⟩

theorem startActual (typed : xs.map Actual.param = HostSignatures.params op)
    (idx : startIndex op = some i) :
    ∃ z, xs[i]? = some (.scalar .Usize z) ∧ (request op xs).start = z.toNat := by
  obtain ⟨z,at',eq⟩ := scalarSlot typed (wordSlots op i (by simp [idx]))
  exact ⟨z,at',by simp [request,HostDispatch.call,start,wordAt,idx,eq]⟩

theorem countActual (typed : xs.map Actual.param = HostSignatures.params op)
    (idx : countIndex op = some i) :
    ∃ z, xs[i]? = some (.scalar .Usize z) ∧ (request op xs).n = z.toNat := by
  obtain ⟨z,at',eq⟩ := scalarSlot typed (wordSlots op i (by simp [idx]))
  exact ⟨z,at',by simp [request,HostDispatch.call,count,wordAt,idx,eq]⟩

theorem wordExact {z : Int} (slot : xs[i]? = some (.scalar .Usize z))
    (ok : Raw.Data.inRange .Usize z = true) :
    (wordAt xs i : Int) = z ∧ wordAt xs i < 2^64 := by
  simp [Raw.Data.inRange,Raw.Data.bits,Raw.Data.signed] at ok
  simp [wordAt,scalarAt,slot]
  omega

def Source.Realizes (xs : List Actual) (a : Input) : Source → Prop
  | .whole j => ∃ bs, xs[j]? = some (.shared bs) ∧ a = .bytes bs
  | .prefixOf j => ∃ bs n, xs[j]? = some (.shared bs) ∧
      xs[j+1]? = some (.scalar .Usize n) ∧ a = .bytes (bs.take n.toNat)
  | .value j t => ∃ z, xs[j]? = some (.scalar t z) ∧ a = .scalar z

theorem observedActual (typed : xs.map Actual.param = HostSignatures.params op)
    {s : Source} (member : s ∈ sources op) : s.Realizes xs (s.read xs) := by
  have good := sourceSlots op s member
  cases s with
  | whole j =>
    obtain ⟨bs,at',eq⟩ := bytesSlot (i := j) typed good.1
    exact ⟨bs,at',by simp [Source.read,eq]⟩
  | prefixOf j =>
    obtain ⟨bs,at',eq⟩ := bytesSlot (i := j) typed good.1
    obtain ⟨z,next,word⟩ := scalarSlot typed good.2.1
    exact ⟨bs,z,at',next,by simp [Source.read,wordAt,word,eq]⟩
  | value j t =>
    obtain ⟨z,at',eq⟩ := scalarSlot (i := j) typed good.1
    exact ⟨z,at',by simp [Source.read,eq]⟩

theorem observationAt (typed : xs.map Actual.param = HostSignatures.params op)
    {a : Input} (seen : (inputs op xs)[i]? = some a) :
    ∃ s, (sources op)[i]? = some s ∧ s.Realizes xs a := by
  rw [inputs,List.getElem?_map] at seen
  obtain ⟨s,slot,rfl⟩ := Option.map_eq_some_iff.mp seen
  exact ⟨s,slot,observedActual typed (List.mem_of_getElem? slot)⟩

/-- A slot is present precisely when the host shape uses it. In
    particular the count for Write and Send bounds the returned value. -/
theorem usage (op : HostOp) :
    let shape := Host.shape (HostDispatch.record op)
    (startIndex op).isSome = decide (shape.window = .offset) ∧
    (countIndex op).isSome = decide (shape.status = .count ∨ shape.window = .count ∨
      shape.window = .offset ∨ shape.window = .seal ∨ shape.window = .decrypt) := by
  cases op <;> decide +kernel

theorem offsetBounds {a b : Int} (s : Host.State)
    (h : op = .Read ∨ op = .ReadAt ∨ op = .Recv)
    (lo : xs[2]? = some (.scalar .Usize a)) (len : xs[3]? = some (.scalar .Usize b))
    (loFits : Raw.Data.inRange .Usize a = true) (lenFits : Raw.Data.inRange .Usize b = true) :
    Host.bounds (request op xs) s = (a,a+b) := by
  have left := (wordExact lo loFits).1
  have right := (wordExact len lenFits).1
  rw [← left,← right]
  rcases h with rfl | rfl | rfl <;> rfl

theorem randomBounds {n : Int} (s : Host.State)
    (len : xs[1]? = some (.scalar .Usize n)) (fits : Raw.Data.inRange .Usize n = true) :
    Host.bounds (request .Random xs) s = (0,n) := by
  rw [← (wordExact len fits).1]
  rfl

theorem writeRange {obs : Host.Observe Inputs} {s : Host.State} {r : Host.Reply} {n : Int}
    (h : op = .Send ∨ op = .Write)
    (len : xs[3]? = some (.scalar .Usize n)) (fits : Raw.Data.inRange .Usize n = true)
    (ok : Host.Admitted obs (request op xs) s r) :
    (-4095 ≤ r.status ∧ r.status ≤ -1) ∨ (0 ≤ r.status ∧ r.status ≤ n) := by
  rw [← (wordExact len fits).1]
  rcases h with rfl | rfl <;> exact ok.1.2

/-- The visible tuple consists of shared bytes, clipped prefixes and
    integer values. No field of an output buffer is tested. -/
def SameInputs (op : HostOp) (xs ys : List Actual) : Prop :=
  (∀ j, Source.whole j ∈ sources op → sharedAt xs j = sharedAt ys j) ∧
  (∀ j, Source.prefixOf j ∈ sources op →
    (sharedAt xs j).take (wordAt xs (j+1)) = (sharedAt ys j).take (wordAt ys (j+1))) ∧
  (∀ j t, Source.value j t ∈ sources op → scalarAt xs t j = scalarAt ys t j)

theorem inputsEq : inputs op xs = inputs op ys ↔ SameInputs op xs ys := by
  simp only [inputs,List.map_inj_left]
  constructor
  · intro h
    exact ⟨fun i mem => Input.bytes.inj (h (.whole i) mem),
      fun i mem => Input.bytes.inj (h (.prefixOf i) mem),
      fun i t mem => Input.scalar.inj (h (.value i t) mem)⟩
  · rintro ⟨whole,cut,num⟩ s mem
    cases s with
    | whole j => exact congrArg Input.bytes (whole j mem)
    | prefixOf j => exact congrArg Input.bytes (cut j mem)
    | value j t => exact congrArg Input.scalar (num j t mem)

private def conceal : Actual → Actual
  | .buffer .. => .buffer 0 []
  | a => a

private theorem concealBytes (xs : List Actual) (i : Nat) :
    sharedAt (xs.map conceal) i = sharedAt xs i := by
  simp only [sharedAt,List.getElem?_map]
  cases xs[i]? with
  | none => rfl
  | some a => cases a <;> rfl

private theorem concealScalar (xs : List Actual) (t : IntTy) (i : Nat) :
    scalarAt (xs.map conceal) t i = scalarAt xs t i := by
  simp only [scalarAt,List.getElem?_map]
  cases xs[i]? with
  | none => rfl
  | some a => cases a <;> rfl

private theorem concealed (op : HostOp) (xs : List Actual) :
    request op (xs.map conceal) = request op xs := by
  have w : wordAt (xs.map conceal) = wordAt xs := by
    funext i
    simp only [wordAt,concealScalar]
  have same : inputs op (xs.map conceal) = inputs op xs := by
    rw [inputsEq]
    simp [SameInputs,concealBytes,concealScalar,w]
  simp only [request,start,count,same,w]

/-- The entire request, including its window, is independent of a
    writable argument's slot, contents and length. Actual write bounds
    are checked separately against the state of the receiving buffer. -/
theorem noOutput (op : HostOp) (before after : List Actual) (i j : Nat) (old new : Host.Bytes) :
    request op (before ++ .buffer i old :: after) = request op (before ++ .buffer j new :: after) := by
  rw [← concealed op (before ++ _),← concealed op (before ++ Actual.buffer j new :: after)]
  simp [conceal]

/-- Two arrays may have different tails if the common part covers all
    bytes requested by the following count. Counts are compared as well. -/
theorem ignoreTails
    (whole : ∀ j, Source.whole j ∈ sources op → sharedAt xs j = sharedAt ys j)
    (num : ∀ j t, Source.value j t ∈ sources op → scalarAt xs t j = scalarAt ys t j)
    (cut : ∀ j, Source.prefixOf j ∈ sources op → ∃ used left right : Host.Bytes,
      sharedAt xs j = used ++ left ∧ sharedAt ys j = used ++ right ∧ wordAt xs (j+1) ≤ used.length) :
    inputs op xs = inputs op ys := by
  refine inputsEq.mpr ⟨whole,?_,num⟩
  intro j mem
  have slot := (sourceSlots op (.prefixOf j) mem).2.2
  have count : wordAt xs (j+1) = wordAt ys (j+1) :=
    congrArg Int.toNat (num _ _ (List.mem_of_getElem? slot))
  obtain ⟨used,left,right,x,y,bound⟩ := cut j mem
  rw [x,y,← count,List.take_append_of_le_length bound,List.take_append_of_le_length bound]

/-- Equal visible inputs imply equal bytes written on two successful
    H4 replies. No equality of the output locations, their prior
    contents, the unmodified tails or the host states is required. -/
theorem sameWrites {obs : Host.Observe Inputs} {s t : Host.State} {r u : Host.Reply}
    (one : Host.Admitted obs (request op xs) s r) (two : Host.Admitted obs (request op ys) t u)
    (h4 : Host.deterministic (Host.shape (HostDispatch.record op)).window = true)
    (same : SameInputs op xs ys) (ok : 0 ≤ r.status) (ok' : 0 ≤ u.status) :
    r.written = u.written :=
  Host.same_inputs one two rfl (inputsEq.mpr same) h4 ok ok'

#print axioms usage
#print axioms offsetBounds
#print axioms randomBounds
#print axioms writeRange
#print axioms inputsEq
#print axioms noOutput
#print axioms ignoreTails
#print axioms sameWrites
#print axioms observationAt
#print axioms layout
#print axioms sourceSlots
#print axioms wordSlots
#print axioms startActual
#print axioms countActual
#print axioms wordExact
#print axioms observedActual
end Makoto.S1.HostLive
