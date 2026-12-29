      rcases header with hp | hp
      · obtain ⟨run,word⟩ := HeaderProgress.Plain.entryReturns @0@ hp
        exact ⟨_,_,_,Or.inl run,word⟩
      · obtain ⟨run,word⟩ := HeaderProgress.Padded.entryReturns @0@ hp
        exact ⟨_,_,_,Or.inr run,word⟩
