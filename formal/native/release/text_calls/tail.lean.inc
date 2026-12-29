theorem @0@VectorBackedge : condTarget @1@ @2@ 8 = some @3@ := by decide +kernel
theorem @0@CursorAdvances : (@4@ : List Nat) = [0x91010021,0xd1010042,0xf101005f] ∧
    (@5@ : Nat) = 0x3cc10434 ∧ (@6@ : List Nat) = [0xd1004042,0xf1003c5f] ∧
    (@7@ : Nat) &&& 0xff00001f = 0xb4000002 ∧
    target @8@ (bits @7@ 5 19) 19 = some @9@ := by decide +kernel
theorem @0@TailDomain (src size start stop p n sp : Nat) (walk : Cursor start stop p n)
    (source : start ≤ stop ∧ stop ≤ size ∧ src+size < limit)
    (stack : @10@ ≤ sp ∧ sp < limit) (loans : Apart (sp-@10@) @10@ src size)
    (taken : ¬ 15 < n ∧ n ≠ 0) :
    tailArgs @11@ @12@ @13@ sp (src+p) n = some ⟨sp-@10@+@14@,src+p,n⟩ ∧
    CopyDomain ⟨sp-@10@+@14@,src+p,n⟩ (sp-@10@+@14@) 16 src size := by
  constructor
  · change some (⟨sp-@10@+@15@-@16@,src+p,n⟩ : Args) = _
    rw [show sp-@10@+@15@-@16@ = sp-@10@+@14@ by omega]
  · exact tailDomain src size start stop p n sp @10@ @14@ walk source
      ⟨stack.1,stack.2,by decide⟩ loans (by omega)
