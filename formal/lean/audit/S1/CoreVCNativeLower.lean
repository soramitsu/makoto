import CoreVCNative

/-! Compute typed native syntax directly from regenerated Core obligations.
The only inputs to this translation beyond the goal are declaration IDs
and a depth limit. Every successful result carries the original syntax
correspondence as an erased proof. -/
namespace Makoto.S1.CoreVC.Native.Lower
open Bridge NativeProof RawGround
set_option autoImplicit false
set_option maxHeartbeats 3000000

private instance : DecidableEq Tag := by
  intro x y
  cases x <;> cases y <;> first | exact isTrue rfl | exact isFalse (by intro h; cases h)

def declarations (bs : Bindings) (ids : List Nat) : List MixedDeclarations.Decl :=
  ids.zip (bs.map fun p => if p.2 = .int then BinderRead.Kind.int else .bool)

def context (bs : Bindings) (ids : List Nat) : Option Context := do
  guard (bs.length = ids.length)
  let ds := declarations bs ids
  if init : (MixedDeclarations.initialize ds 0).isSome = true then
    if types : ds.map Prod.snd = bs.map (fun p => if p.2 = .int then BinderRead.Kind.int else .bool) then
      return ⟨bs,ds,init,types⟩
    else none
  else none

structure Value (c : Context) (d : Nat) (x : Term) where
  tag : Tag
  raw : Raw
  link : Link c d tag x raw

variable {c : Context} {d : Nat} {x y : Term}

def expect (k : Tag) (v : Value c d x) : Option {a : Raw // Link c d k x a} :=
  if ok : v.tag = k then some ⟨v.raw,ok ▸ v.link⟩ else none

def binary {t : Term} {out : Tag} (k : Tag) (op : Infix)
    (build : ∀ {a b}, Link c d k x a → Link c d k y b →
      Link c (d+1) out t (.infixOp op a b))
    (left : Option (Value c d x)) (right : Option (Value c d y)) :
    Option (Value c (d+1) t) := do
  let a ← expect k (← left)
  let b ← expect k (← right)
  return ⟨out,_,build a.property b.property⟩

def equality {t : Term} (op : Infix)
    (num : ∀ {a b}, Link c d .number x a → Link c d .number y b →
      Link c (d+1) .formula t (.infixOp op a b))
    (bit : ∀ {a b}, Link c d .bit x a → Link c d .bit y b →
      Link c (d+1) .formula t (.infixOp op a b))
    (left : Option (Value c d x)) (right : Option (Value c d y)) :
    Option (Value c (d+1) t) := do
  let a ← left
  match a.tag with
  | .number => binary .number op num (some a) right
  | .bit => binary .bit op bit (some a) right
  | .formula => none

def term (c : Context) : (d : Nat) → (x : Term) → Option (Value c d x)
  | 0, _ => none
  | _+1, .var i =>
    match found : c.ds[i]? with
    | some (id,.int) => some ⟨.number,.var id,.number found⟩
    | some (id,.bool) => some ⟨.bit,.var id,.bit found⟩
    | _ => none
  | _+1, .int n =>
    if ok : -(2^127) ≤ n ∧ n < 2^127 then some ⟨.number,.int n,.int ok⟩ else none
  | _+1, .bool v => some ⟨.bit,.bool v,.bool⟩
  | _+1, .truth v => some ⟨.formula,.prop v,.truth⟩
  | d+1, .neg x => do
    let t ← expect .number (← term c d x)
    return ⟨.number,.unary .neg t.val,.neg t.property⟩
  | d+1, .decide x => do
    let t ← expect .formula (← term c d x)
    return ⟨.bit,.app (.const "decide") [t.val],.toBit t.property⟩
  | d+1, .add x y => binary .number .add Link.add (term c d x) (term c d y)
  | d+1, .sub x y => binary .number .sub Link.sub (term c d x) (term c d y)
  | d+1, .mul x y => binary .number .mul Link.mul (term c d x) (term c d y)
  | d+1, .lt x y => binary .number .lt Link.lt (term c d x) (term c d y)
  | d+1, .le x y => binary .number .le Link.le (term c d x) (term c d y)
  | d+1, .gt x y => binary .number .gt Link.gt (term c d x) (term c d y)
  | d+1, .ge x y => binary .number .ge Link.ge (term c d x) (term c d y)
  | d+1, .eq x y => equality .eq Link.eq Link.eqBit (term c d x) (term c d y)
  | d+1, .ne x y => equality .ne Link.ne Link.neBit (term c d x) (term c d y)
  | d+1, .and x y => binary .formula .and Link.and (term c d x) (term c d y)
  | d+1, .or x y => binary .formula .or Link.or (term c d x) (term c d y)
  | d+1, .imp x y => binary .formula .imp Link.imp (term c d x) (term c d y)
  | d+1, .iff x y => binary .formula .iff Link.iff (term c d x) (term c d y)
  | _+1, _ => none

def formula (c : Context) (d : Nat) (t : Term) : Option {a : Raw // Link c d .formula t a} :=
  (term c d t).bind (expect .formula)

def hypotheses (c : Context) (d : Nat) :
    (ts : List Term) → Option {ps : List Raw // Each (Link c d .formula) ts ps}
  | [] => some ⟨[],.nil⟩
  | x :: xs => do
    let h ← formula c d x
    let hs ← hypotheses c d xs
    return ⟨h.val :: hs.val,.cons h.property hs.property⟩


/-- The computation recovers every typed Link judgment. This excludes
ambiguity even when an equality is well formed for different sorts. -/
theorem complete {k : Tag} {a : Raw} (h : Link c d k x a) :
    term c d x = some ⟨k,a,h⟩ := by
  induction h with
  | number hit | bit hit =>
    rw [term]
    split <;> simp_all only [Option.some.injEq, Prod.mk.injEq] <;> subst_vars <;> first | rfl | contradiction | grind
  | int ok => simp only [term,dif_pos ok]
  | bool | truth => rfl
  | neg _ ih | toBit _ ih =>
    simp only [term,ih]
    rfl
  | _ _ _ ih j =>
    simp only [term,ih,j]
    rfl

theorem unique {k k' : Tag} {a b : Raw}
    (h : Link c d k x a) (j : Link c d k' x b) : k = k' ∧ a = b := by
  have eq := Option.some.inj ((complete h).symm.trans (complete j))
  exact ⟨congrArg Value.tag eq,congrArg Value.raw eq⟩

theorem formula_complete {a : Raw} (h : Link c d .formula x a) :
    formula c d x = some ⟨a,h⟩ := by
  rw [formula,complete h]
  rfl

theorem hypotheses_complete {ts : List Term} {ps : List Raw}
    (h : Each (Link c d .formula) ts ps) : hypotheses c d ts = some ⟨ps,h⟩ := by
  induction h with
  | nil => rfl
  | cons head _ ih =>
    rw [hypotheses,formula_complete head,ih]
    rfl

theorem context_success (bs : Bindings) (ids : List Nat)
    (h : context bs ids = some c) : c.bs = bs ∧ c.ds = declarations bs ids := by
  unfold context at h
  by_cases len : bs.length = ids.length
  · simp only [guard,if_pos len,pure,bind,Option.bind_some] at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    cases h
    exact ⟨rfl,rfl⟩
  · simp [guard,len,failure] at h

#print axioms complete
#print axioms unique
#print axioms hypotheses_complete
#print axioms context_success

end Makoto.S1.CoreVC.Native.Lower
