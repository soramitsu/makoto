intro layout failed marked heap pos callee
rcases layout with ⟨l, bound⟩
have cases : l = 0 ∨ l = 1 ∨ l = 2 := by omega
rcases cases with h | h | h <;> subst l <;> cases failed <;> cases marked <;>
  cases h0 : (callee false heap pos).1 <;> cases h1 : (callee true heap pos).1 <;>
  simp +ground [h0, h1]
