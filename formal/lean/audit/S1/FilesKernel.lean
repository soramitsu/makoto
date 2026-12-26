import HostBuffers

/-! Arithmetic and byte-window arguments for the Windows FILES example.
    The host contract allows all admissions below, even a short read or a
    failure that changes the middle byte. -/
namespace Makoto.S1.Files
set_option autoImplicit false

section Status
variable {z tmp result limit : Int}

theorem nonzero (range : (-4095 ≤ z ∧ z ≤ -1) ∨ z ≥ 1)
    (first : tmp = z) (last : result = tmp) : result ≠ 0 := by omega

theorem count (bound : 0 ≤ limit) (range : (-4095 ≤ z ∧ z ≤ -1) ∨ (0 ≤ z ∧ z ≤ limit))
    (first : tmp = z) (last : result = tmp) : -4095 ≤ result ∧ result ≤ limit := by omega

theorem nonpositive (range : (-4095 ≤ z ∧ z ≤ -1) ∨ z = 0)
    (first : tmp = z) (last : result = tmp) : result ≤ 0 := by omega

theorem envLower (range : (-4095 ≤ z ∧ z ≤ -1) ∨ 0 ≤ z)
    (first : tmp = z) (last : result = tmp) : result ≥ -4095 := by omega

end Status

section ReadAt
variable {old current written result : List Int}

/-- Return through the writable parameter and then the assigned local. -/
theorem returnedLength (initial : Seq.len old = 3) (same : Seq.len current = Seq.len old)
    (assigned : result = current) : Seq.len result = 3 := by rw [assigned,same,initial]

def Valid (old : List Int) : Prop := 0 ≤ (1 : Int) ∧ (1 : Int) ≤ 1+1 ∧ 1+1 ≤ Seq.len old

/-- The original assertion only sees the splice and its guarded width.
    It does not assume that the read succeeded or that its input file
    contains any particular byte. -/
theorem readFrame (initial : old = List.replicate 3 7)
    (width : Valid old → Seq.len written = 1+1-1)
    (patch : Valid old → current = V2.list_splice old 1 (1+1) written)
    (assigned : result = current) :
    Seq.get result 0 = 7 ∧ Seq.get result 2 = 7 := by
  have guard : Valid old := by rw [initial]; unfold Valid; decide
  have one := width guard
  simp [Seq.len] at one
  obtain ⟨b,byte⟩ := List.length_eq_one_iff.mp (show written.length = 1 by omega)
  rw [assigned,patch guard,initial,byte]
  exact ⟨rfl,rfl⟩

end ReadAt

section HostCall
open Host HostBuffers
variable {X : Type} {obs : Observe X} {inputs : X} {r : Reply}

def readAt (inputs : X) : Call X := ⟨.readAt,1,1,inputs⟩
def before : State := ⟨0,[7,7,7]⟩

/-- The protected byte positions, bounds and status follow simultaneously
    for the read-at request from every permitted host response. -/
theorem fromReply (ok : Admitted obs (readAt inputs) before r) :
    let current := integers (applyReply (readAt inputs) before r).buf
    (-4095 ≤ r.status ∧ r.status ≤ 1) ∧ Seq.len current = 3 ∧
      Seq.get current 0 = 7 ∧ Seq.get current 2 = 7 := by
  have facts := hostFacts ok
  exact ⟨count (by decide) facts.range rfl rfl,
    returnedLength rfl facts.sameLength rfl,
    readFrame rfl (fun h => (facts.splice h).1) (fun h => (facts.splice h).2) rfl⟩

theorem readIff : Admitted obs (readAt inputs) before r ↔
    -4095 ≤ r.status ∧ r.status ≤ 1 ∧ r.written.length = 1 := by
  simp [Admitted,rangeOK,readAt,before,bounds,shape,endpoints,Inside,deterministic,success]
  have low : Ty.i64.min = -9223372036854775808 := rfl
  have high : Ty.i64.max = 9223372036854775807 := rfl
  simp only [Ty.Fits,low,high]
  omega

/-- Exact possibilities, including the error paths. The caller must check
    the returned byte at run time even after a one-byte success. -/
theorem possible (obs : Observe X) (inputs : X) (z : Int) (result : Bytes) :
    (∃ reply, Admitted obs (readAt inputs) before reply ∧
      applyReply (readAt inputs) before reply = ⟨z,result⟩) ↔
      -4095 ≤ z ∧ z ≤ 1 ∧ ∃ b : Fin 256, result = [7,b,7] := by
  constructor
  · rintro ⟨⟨status,written⟩,ok,answer⟩
    obtain ⟨low,high,one⟩ := readIff.mp ok
    obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp (show written.length = 1 by omega)
    change State.mk status [7,b,7] = _ at answer
    cases answer
    exact ⟨low,high,b,rfl⟩
  · rintro ⟨low,high,b,rfl⟩
    exact ⟨⟨z,[b]⟩,readIff.mpr ⟨low,high,rfl⟩,rfl⟩

end HostCall
end Makoto.S1.Files
