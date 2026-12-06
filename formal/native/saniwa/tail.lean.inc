intro regs sp mem
dsimp only
first
| rfl
| congr 2
  funext r
  split
  · split <;> split <;> first | rfl | exfalso; bv_omega
  · rfl
