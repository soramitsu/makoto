
syntax "fact" : tactic
macro_rules
  | `(tactic| fact) => `(tactic| first
    | rfl
    | decide
    | omega
    | (constructor <;> omega)
    | (intro w hw hl; simp only [Makoto.Seq.len, Makoto.Seq.push, List.length_nil, List.length_cons, List.length_append, List.length_singleton] at hl; omega))

syntax "absurd" : tactic
macro_rules
  | `(tactic| absurd) => `(tactic| first
    | omega
    | decide
    | (intro hc; exact hc)
    | (intro hc; exact hc rfl)
    | (intro hc; simp_all))

