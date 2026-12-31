import HostProjectedEdgeCorrect

/-! A small executable proof procedure for the emitted obligations.
    It can use an entry fact, weaken a strict bound, introduce a premise
    and combine claims. Exhaustion and unsupported claims fail closed. -/
namespace Makoto.S1.HostReserve.Projected.Edge
open Schema Raw Full HostLive HostBox Controls
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g root : Func} {s t u : Store} {i j k n fid depth r : Nat}
    {op : StmtKind} {o : Schema.Operand} {q : Schema.Place} {c : Config Window}
    {obs : Machine.Obs} {a : Request obs} {m z : HostBox.Memory obs} {d : HostBox.Change obs}
    {ids : List Nat} {hint : Option Nat} {args : List Full.Value} {oracle : Heap.Oracle}
    {site used : Nat} {loc : Schema.Span} {x y : Window} {inputs : List Arg}
    {ghosts : List Spec} {dst : Option Nat} {vs : List Full.Value} {st : Callee.Stack}
    {bytes : List UInt8} {code : Block} {paths : List Post.Path} {tgt : Config Window}
    {v w : Full.Value} {env nextEnv : Lengths.Origin} {stack : Spine Window}

variable {facts : List Goal.Term} {qs : List Question} {term : Goal.Term} {ρ : Goal.Valuation}

def prove : Nat → List Goal.Term → Goal.Term → Bool
  | 0,_,_ => false
  | n+1,hyps,t =>
    if t ∈ hyps then true else
    match t with
    | .prop b => b
    | .bin .eq a b => decide (a = b)
    | .bin .le a b => decide (a = b ∨ Goal.Term.bin .lt a b ∈ hyps)
    | .bin .and a b => prove n hyps a && prove n hyps b
    | .bin .imp a b => prove n (a::hyps) b
    | _ => false

def accepts (root : Func) (n : Nat) (facts : List Goal.Term) (qs : List Question) :=
  (goals root facts qs).all fun ob => prove n ob.hyps ob.claim

variable [Goal.Meaning]

theorem proved (h : Satisfied p ρ facts) (yes : prove n facts term = true) :
    term.holds p ρ := by
  induction n generalizing facts term with
  | zero => contradiction
  | succ n ih =>
    rw [prove.eq_def] at yes
    dsimp only at yes
    split at yes
    · exact h _ ‹_›
    split at yes <;> try contradiction
    · exact Goal.Term.holdsProp.mpr yes
    · cases of_decide_eq_true yes; exact Goal.Term.holdsEq.mpr rfl
    · apply Goal.Term.holdsLe.mpr
      rcases of_decide_eq_true yes with eq|mem
      · cases eq; exact Int.le_refl _
      exact Int.le_of_lt (Goal.Term.holdsLt.mp (h _ mem))
    · obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp yes
      exact Goal.Term.holdsAnd.mpr ⟨ih h left,ih h right⟩
    apply Goal.Term.holdsImp.mpr
    intro extra
    apply ih _ yes
    intro a mem
    rcases List.mem_cons.mp mem with rfl|tail
    · exact extra
    exact h _ tail

theorem valid (ok : accepts root n facts qs = true) : AllGoals p root facts qs := by
  intro ob mem ρ _ h
  exact proved h (List.all_eq_true.mp ok ob mem)

#print axioms proved
#print axioms valid
end Makoto.S1.HostReserve.Projected.Edge
