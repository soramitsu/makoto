
theorem indirectStoreInventory :
    (f.code.filterMap fun (pc,w) => if indirectStore w then some pc else none) = @0@ := by
  decide +kernel
