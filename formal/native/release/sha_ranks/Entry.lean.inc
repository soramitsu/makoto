namespace E@0@
def raw : Array Nat := #[@1@]
def header := (raw.extract @2@ @3@).toList
theorem samePhase : (raw.extract @3@ @4@).toList = raw@5@ := by decide +kernel
theorem bindsHeader : setup @6@ @7@ @8@ @9@ header = some @10@ := by decide +kernel
example : setup @6@ @7@ @8@ @9@ (header.set 0 @11@) = none := by decide +kernel
theorem bindsCounter : lift @5@ @9@ @12@ raw@5@ = some down := by decide +kernel
theorem bindsCompressor : @13@.machineWords = [@14@] := by decide +kernel
def atPC (p : Nat) : Option Norito.Release.ShaEntry.Event := do
  guard (@0@ ≤ p && p < @15@ && (p-@0@)%4 == 0)
  if p = @6@ then return .bytes @8@
  guard (!(p > @6@ && p < @8@))
  let w ← raw[(p-@0@)/4]?
  return .op (← Norito.Release.Bounds.decode env false @0@ @15@ p w)
def phase (budget : Nat) : Prop :=
  setup @6@ @7@ @8@ @9@ header = some @10@ ∧
  (raw.extract @3@ @4@).toList = raw@5@ ∧
  lift @5@ @9@ @12@ raw@5@ = some down ∧
  @13@.machineWords = [@14@] ∧
  ∀ n : Nat, n < W → ∀ z : Bool, if n = 0 then @16@ ≤ budget else
    ∃ k, @10@+k ≤ budget ∧
      Norito.Native.StreamBounds.Finishes down @17@ @13@.machine k ⟨2,n,z⟩
theorem phaseBound : phase @18@ := by
  refine ⟨bindsHeader, samePhase, bindsCounter, bindsCompressor, ?_⟩
  intro n fits z; split
  · decide
  · refine ⟨(13*n+11)*@19@, ?_, complete@5@ n z (by omega) fits down lifted@5@⟩
    simp [W] at fits; omega
abbrev Done := Norito.Release.ShaEntry.Finishes atPC IsFinalizer phase
@20@theorem entryFinishes : Done @0@ @21@ := p@0@
end E@0@
