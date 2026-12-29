theorem paddingDecode_@0@ : padBounds [@1@] = some (@2@,@3@) := by decide +kernel
theorem paddingTarget_@0@ : (@4@ : Nat) = 37*2^26 + (@5@-@6@)/4 := by decide +kernel
theorem paddingSafe_@0@ (n : BitVec 64) : paddingSafe @7@ (@8@) @2@ @3@
    ⟨n.toNat%@9@, Nat.mod_lt _ (by decide)⟩ = true := by
  have finite : ∀ r : Fin @9@, paddingSafe @7@ (@8@) @2@ @3@ r = true := by decide +kernel
  exact finite _
