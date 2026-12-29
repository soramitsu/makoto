theorem @0@Decoded : decodeDispatch @1@ @2@ @3@ @4@ @5@ = some (⟨@6@,@7@,@8@,@9@⟩ : Arms) := by decide +kernel
theorem @0@Dispatch (dst src count : Nat) (positive : 0 < count) :
    ((decodeDispatch @1@ @2@ @3@ @4@ @5@).map (fun r => dispatch r (⟨dst,src,count⟩ : Args)) = some @7@ ↔ Apart dst count src count) ∧
    ((decodeDispatch @1@ @2@ @3@ @4@ @5@).map (fun r => dispatch r (⟨dst,src,count⟩ : Args)) = some @8@ ↔ dst < src ∧ src < dst+count) := by
  rw [@0@Decoded]
  simpa using dispatchDomain (⟨@6@,@7@,@8@,@9@⟩ : Arms) (⟨dst,src,count⟩ : Args) positive (by decide +kernel)
@10@theorem @0@CallDomain (out cap off src size count : Nat) (positive : 0<count)
    (address : out+cap < limit ∧ src+size < limit)
    (fits : off ≤ cap ∧ count ≤ cap-off ∧ count ≤ size) :
    let a : Args := ⟨out+off,src,count⟩
    (((decodeDispatch @1@ @2@ @3@ @4@ @5@).map (fun r => dispatch r a) = some @7@) → CopyDomain a out cap src size) ∧
    (((decodeDispatch @1@ @2@ @3@ @4@ @5@).map (fun r => dispatch r a) = some @8@) → MoveDomain a out cap src size ∧
      a.dst < a.src ∧ a.src < a.dst+a.n) ∧
    (Apart out cap src size → (decodeDispatch @1@ @2@ @3@ @4@ @5@).map (fun r => dispatch r a) = some @7@) := by
  dsimp only
  obtain ⟨copyIff,moveIff⟩ := @0@Dispatch (out+off) src count positive
  have bound : MoveDomain ⟨out+off,src,count⟩ out cap src size := by
    simp only [MoveDomain, Within] at *; omega
  exact ⟨fun h => ⟨bound,copyIff.mp h⟩, fun h => ⟨bound,moveIff.mp h⟩,
      fun h => copyIff.mpr (subloan _ _ _ _ _ _ h address fits).2⟩
