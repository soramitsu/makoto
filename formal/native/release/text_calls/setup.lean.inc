theorem @0@Args (dst src count : Nat) (rest : Nat → Nat) :
    setup @1@ (fun i => if i = @2@ then dst else if i = @3@ then src else
      if i = @4@ then count else rest i) = some (⟨dst,src,count⟩ : Args) := by rfl
