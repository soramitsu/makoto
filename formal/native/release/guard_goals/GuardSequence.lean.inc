def save@0@ : List Nat := [@1@]
def guard@0@ : List Nat := [@2@]
def failure@0@ : List Nat := [@3@]
theorem save@0@Decoded : decodeAll @4@ save@0@ = some [.adrp @5@ @6@, .load @5@ @5@ @7@, .load @5@ @5@ 0, .store @5@ 29 @8@] := by decide +kernel
theorem guard@0@Decoded : decodeAll @9@ guard@0@ = some [@10@, .compare @11@ @12@, .bne @13@] := by decide +kernel
theorem failure@0@Decoded : decodeAll @13@ failure@0@ = some [.bl @14@] := by decide +kernel
theorem save@0@Effect (slide : W) (s : State) : observes slide @4@ (decodeAll @4@ save@0@) s
    (fun pc last => pc = @15@ ∧ last.mem = store64 s.mem (s.reg 29 + @8@) (guardValue s.mem (slide+@16@)) ∧
        load64 last.mem (s.reg 29 + @8@) = guardValue s.mem (slide+@16@)) := by
  refine ⟨_, save@0@Decoded, ?_⟩
  simp [execute, step, put, guardValue, BitVec.add_assoc, load_store_self]
theorem guard@0@Effect (slide : W) (s : State) : observes slide @9@ (decodeAll @9@ guard@0@) s
    (fun pc last => pc = (if guardValue s.mem (slide+@16@) = load64 s.mem (s.reg 29 + @8@) then @17@ else @13@)
      ∧ last.mem = s.mem) := by
  refine ⟨_, guard@0@Decoded, ?_⟩
  simp [execute, step, put, guardValue, BitVec.add_assoc]
theorem failure@0@Effect (slide : W) (s : State) : observes slide @13@ (decodeAll @13@ failure@0@) s
    (fun pc last => pc = @14@ ∧ last.reg 30 = slide+@18@ ∧ last.mem = s.mem) := by
  refine ⟨_, failure@0@Decoded, ?_⟩
  simp [execute, step, put]
theorem guard@0@Normal (slide : W) (s t : State)
    (stable : guardValue s.mem (slide+@16@) = guardValue t.mem (slide+@16@))
    (preserved : load64 t.mem (t.reg 29 + @8@) = load64
      (store64 s.mem (s.reg 29 + @8@) (guardValue s.mem (slide+@16@))) (s.reg 29 + @8@)) :
    observes slide @9@ (decodeAll @9@ guard@0@) t
      (fun pc last => pc = @17@ ∧ last.mem = t.mem) := by
  obtain ⟨ops, decoded, nextPc, memory⟩ := guard@0@Effect slide t
  refine ⟨ops, decoded, ?_, memory⟩
  simp only [load_store_self] at preserved
  exact nextPc.trans (if_pos (stable.symm.trans preserved.symm))
