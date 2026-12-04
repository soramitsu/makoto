  have maximum : cap ≤ (0xffffffffffffffff : W) := by change cap.toNat ≤ 18446744073709551615; have one := cap.isLt; omega
  by_cases h0 : 6 ≤ cap
  ·
    by_cases h1 : tagLen ≤ cap-6
    ·
      by_cases h2 : bodyLen ≤ cap-6-tagLen
      ·
        obtain ⟨h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩ := roomFacts cap tagLen bodyLen h0 h1 h2
        rcases canonical utf1 ok.1 with u1|u1
        ·
          right; right; right; right; left; simp [projected4,fixed4,abi4,armHI, *] <;> bv_omega
        ·
          rcases canonical utf2 ok.2 with u2|u2
          ·
            right; right; right; right; right; left; simp [projected5,fixed5,abi5,armHI, *] <;> bv_omega
          ·
            by_cases t : tagLen=0
            · by_cases b : bodyLen=0
              ·
                right; right; right; right; right; right; right; right; simp [projected8,fixed8,abi8,armHI, *] <;> bv_omega
              ·
                right; right; right; right; right; right; left; simp [projected6,fixed6,abi6,armHI, *] <;> bv_omega
            · by_cases b : bodyLen=0
              ·
                right; right; right; right; right; right; right; left; simp [projected7,fixed7,abi7,armHI, *] <;> bv_omega
              ·
                left; simp [projected0,fixed0,abi0,armHI, *] <;> bv_omega
      ·
        right; right; right; left; simp [projected3,fixed3,abi3,armHI, *] <;> bv_omega
    ·
      right; right; left; simp [projected2,fixed2,abi2,armHI, *] <;> bv_omega
  ·
    right; left; simp [projected1,fixed1,abi1,armHI, *] <;> bv_omega
