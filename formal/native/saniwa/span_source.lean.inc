let want := callee (@MODE@) heap pos
  let expected := if failed then (pos, true, marked, 0, heap) else (if want.1 then want.2.1 else pos, !want.1, marked || (want.1 && (layout.val == 1) && @LENGTH@), 0, want.2.2)
