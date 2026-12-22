import CoreVCNativeTerm

/-! A syntactic relation keeps both original trees, including operand order,
the explicit coercion from Prop to Bool, and the IDs at each variable use.
Equivalence of two propositions by itself cannot witness this relation. -/
namespace Makoto.S1.CoreVC.Native
open Bridge NativeProof RawGround
set_option autoImplicit false

inductive Link (c : Context) : Nat → Tag → Bridge.Term → Raw → Prop where
  | number {d i id : Nat} : c.ds[i]? = some (id,.int) →
      Link c (d+1) .number (.var i) (.var id)
  | bit {d i id : Nat} : c.ds[i]? = some (id,.bool) →
      Link c (d+1) .bit (.var i) (.var id)
  | int {d : Nat} {n : Int} : -(2^127) ≤ n ∧ n < 2^127 →
      Link c (d+1) .number (.int n) (.int n)
  | bool {d : Nat} {v : Bool} : Link c (d+1) .bit (.bool v) (.bool v)
  | truth {d : Nat} {v : Bool} : Link c (d+1) .formula (.truth v) (.prop v)
  | neg {d : Nat} {x : Bridge.Term} {a : Raw} :
      Link c d .number x a → Link c (d+1) .number (.neg x) (.unary .neg a)
  | toBit {d : Nat} {x : Bridge.Term} {a : Raw} : Link c d .formula x a →
      Link c (d+1) .bit (.decide x) (.app (.const "decide") [a])
  | add {d : Nat} {x y : Bridge.Term} {a b : Raw} :
      Link c d .number x a → Link c d .number y b →
      Link c (d+1) .number (.add x y) (.infixOp .add a b)
  | sub {d : Nat} {x y : Bridge.Term} {a b : Raw} :
      Link c d .number x a → Link c d .number y b →
      Link c (d+1) .number (.sub x y) (.infixOp .sub a b)
  | mul {d : Nat} {x y : Bridge.Term} {a b : Raw} :
      Link c d .number x a → Link c d .number y b →
      Link c (d+1) .number (.mul x y) (.infixOp .mul a b)
  | lt {d : Nat} {x y : Bridge.Term} {a b : Raw} :
      Link c d .number x a → Link c d .number y b →
      Link c (d+1) .formula (.lt x y) (.infixOp .lt a b)
  | le {d : Nat} {x y : Bridge.Term} {a b : Raw} :
      Link c d .number x a → Link c d .number y b →
      Link c (d+1) .formula (.le x y) (.infixOp .le a b)
  | gt {d : Nat} {x y : Bridge.Term} {a b : Raw} :
      Link c d .number x a → Link c d .number y b →
      Link c (d+1) .formula (.gt x y) (.infixOp .gt a b)
  | ge {d : Nat} {x y : Bridge.Term} {a b : Raw} :
      Link c d .number x a → Link c d .number y b →
      Link c (d+1) .formula (.ge x y) (.infixOp .ge a b)
  | eq {d : Nat} {x y : Bridge.Term} {a b : Raw} :
      Link c d .number x a → Link c d .number y b →
      Link c (d+1) .formula (.eq x y) (.infixOp .eq a b)
  | ne {d : Nat} {x y : Bridge.Term} {a b : Raw} :
      Link c d .number x a → Link c d .number y b →
      Link c (d+1) .formula (.ne x y) (.infixOp .ne a b)
  | and {d : Nat} {x y : Bridge.Term} {a b : Raw} :
      Link c d .formula x a → Link c d .formula y b →
      Link c (d+1) .formula (.and x y) (.infixOp .and a b)
  | or {d : Nat} {x y : Bridge.Term} {a b : Raw} :
      Link c d .formula x a → Link c d .formula y b →
      Link c (d+1) .formula (.or x y) (.infixOp .or a b)
  | imp {d : Nat} {x y : Bridge.Term} {a b : Raw} :
      Link c d .formula x a → Link c d .formula y b →
      Link c (d+1) .formula (.imp x y) (.infixOp .imp a b)
  | iff {d : Nat} {x y : Bridge.Term} {a b : Raw} :
      Link c d .formula x a → Link c d .formula y b →
      Link c (d+1) .formula (.iff x y) (.infixOp .iff a b)
  | eqBit {d : Nat} {x y : Bridge.Term} {a b : Raw} :
      Link c d .bit x a → Link c d .bit y b →
      Link c (d+1) .formula (.eq x y) (.infixOp .eq a b)
  | neBit {d : Nat} {x y : Bridge.Term} {a b : Raw} :
      Link c d .bit x a → Link c d .bit y b →
      Link c (d+1) .formula (.ne x y) (.infixOp .ne a b)

theorem Link.aligned {c : Context} {d : Nat} {k : Tag} {x : Bridge.Term} {a : Raw}
    (link : Link c d k x a) : Aligned c d k x a := by
  induction link with
  | number h => exact .number h
  | bit h => exact .bit h
  | int h => exact .int _ h
  | bool => exact .bool _
  | truth => exact .truth _
  | neg _ ih => exact ih.neg
  | toBit _ ih => exact ih.toBit
  | add _ _ l r => exact l.add r
  | sub _ _ l r => exact l.sub r
  | mul _ _ l r => exact l.mul r
  | lt _ _ l r => exact l.lt r
  | le _ _ l r => exact l.le r
  | gt _ _ l r => exact l.gt r
  | ge _ _ l r => exact l.ge r
  | eq _ _ l r => exact l.eq r
  | ne _ _ l r => exact l.ne r
  | and _ _ l r => exact l.and r
  | or _ _ l r => exact l.or r
  | imp _ _ l r => exact l.imp r
  | iff _ _ l r => exact l.iff r
  | eqBit _ _ l r => exact l.eqBit r
  | neBit _ _ l r => exact l.neBit r

/-- The clause-by-clause reading for arbitrary finite ordered lists. -/
inductive Each {α β : Type} (P : α → β → Prop) : List α → List β → Prop where
  | nil : Each P [] []
  | cons {x : α} {y : β} {xs : List α} {ys : List β} :
      P x y → Each P xs ys → Each P (x :: xs) (y :: ys)

theorem Each.length {α β : Type} {P : α → β → Prop} {xs : List α} {ys : List β}
    (h : Each P xs ys) : xs.length = ys.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

theorem Link.proposition {c : Context} {d : Nat} {x : Bridge.Term} {a : Raw}
    (link : Link c d .formula x a) {ρ : Bridge.Env} (fit : Fits c.bs ρ) :
    x.holds ρ ↔ DirectFormula.original d a (MixedGoal.sourceEnv c.ds (assignAt c ρ)) = some (.p true) := by
  obtain ⟨v,left,right⟩ := link.aligned ρ fit
  change Bool at v
  cases v <;> simp [Bridge.Term.holds,left,right,Tag.code,Tag.value,codeBit]

theorem premises {c : Context} {d : Nat} {ts : List Bridge.Term} {ps : List Raw}
    (links : Each (Link c d .formula) ts ps) {ρ : Bridge.Env} (fit : Fits c.bs ρ)
    (holds : Holds ts ρ) :
    ∀ p ∈ ps, DirectFormula.original d p (MixedGoal.sourceEnv c.ds (assignAt c ρ)) = some (.p true) := by
  induction links with
  | nil => simp
  | cons head _ ih =>
    intro p mem
    rcases List.mem_cons.mp mem with rfl | later
    · exact (head.proposition fit).mp (holds _ (by simp))
    · exact ih (fun t mt => holds _ (List.mem_cons_of_mem _ mt)) p later

end Makoto.S1.CoreVC.Native
