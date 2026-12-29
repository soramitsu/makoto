private def trail_@0@ : List Mark := [@1@]
private theorem @0@ : Guaranteed (@2@ : Case) := by
  have steps := chainSound (show chain program (@2@ : Case) ⟨⟨0,0,0⟩,@3@⟩ trail_@0@ = true by decide +kernel)
  exact ⟨@3@,steps,by decide,by decide,by decide⟩
