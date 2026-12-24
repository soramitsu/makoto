import Std

/-! Structured control for arbitrary operations that may fail. Each primitive
block may use fresh choices. Tests and returns fail if their values are missing or
have the wrong shape. Fuel measures nesting and loop recursion. -/
namespace Makoto.S1.Control
set_option autoImplicit false

inductive Tree (Op : Type) where
  | skip
  | run (ops : Op)
  | seq (first rest : Tree Op)
  | branch (slot : Nat) (yes no : Tree Op)
  | loop (head : Op) (slot : Nat) (body : Tree Op)
  | stop (slot : Option Nat)
  | jump (leave : Bool) (depth : Nat)

inductive Exit (V : Type) where
  | normal
  | ret (value : Option V)
  | jump (leave : Bool) (depth : Nat)

structure Model (S Op C V : Type) where
  run : C → Op → S → Option S
  test : Nat → S → Option Bool
  result : Nat → S → Option V

variable {S Op C V : Type}

structure Done (S V : Type) where
  label : Exit V
  state : S
  cursor : Nat

def proceed (s : S) (i : Nat) : Done S V := ⟨.normal,s,i⟩

def eval (m : Model S Op C V) (o : Nat → C) :
    Nat → Tree Op → S → Nat → Option (Done S V)
  | 0,_,_,_ => none
  | f+1,c,s,i => match c with
    | .skip => some (proceed s i)
    | .run a => (m.run (o i) a s).map fun t => proceed t (i+1)
    | .jump b d => some ⟨.jump b d,s,i⟩
    | .stop none => some ⟨.ret none,s,i⟩
    | .stop (some j) => (m.result j s).map fun v => ⟨.ret (some v),s,i⟩
    | .seq a b => do
      let r ← eval m o f a s i
      match r.label with
      | .normal => eval m o f b r.state r.cursor
      | _ => return r
    | .branch j a b => do
      let cond ← m.test j s
      eval m o f (if cond then a else b) s i
    | .loop h j a => do
      let t ← m.run (o i) h s
      let cond ← m.test j t
      if cond then
        let r ← eval m o f a t (i+1)
        match r.label with
        | .ret _ => return r
        | .jump true 0 => return proceed r.state r.cursor
        | .jump b (d+1) => return ⟨.jump b d,r.state,r.cursor⟩
        | .normal | .jump false 0 => eval m o f (.loop h j a) r.state r.cursor
      else return proceed t (i+1)

abbrev Post (S V : Type) := Exit V → S → Prop

def chain (q : Post S V) (k : S → Prop) : Post S V
  | .normal => k
  | e => q e

def again (q : Post S V) (k : S → Prop) : Post S V
  | .jump b (d+1) => q (.jump b d)
  | .normal | .jump false 0 => k
  | .jump true 0 => q .normal
  | .ret v => q (.ret v)

/-- Loop obligations quantify over the local invariants and any strictly
smaller natural rank. Exiting the loop does not require decreasing the rank. -/
def pre (m : Model S Op C V) : Tree Op → Post S V → S → Prop
  | .skip,q,s => q .normal s
  | .run a,q,s => ∀ c, ∃ t, m.run c a s = some t ∧ q .normal t
  | .jump b d,q,s => q (.jump b d) s
  | .stop none,q,s => q (.ret none) s
  | .stop (some j),q,s => ∃ v, m.result j s = some v ∧ q (.ret (some v)) s
  | .seq a b,q,s => pre m a (chain q (pre m b q)) s
  | .branch j a b,q,s =>
      ∃ cond, m.test j s = some cond ∧ if cond then pre m a q s else pre m b q s
  | .loop h j a,q,s =>
      ∃ inv : Nat → S → Prop, (∃ k, inv k s) ∧
        ∀ k u, inv k u → ∀ c, ∃ t cond, m.run c h u = some t ∧ m.test j t = some cond ∧
          if cond then pre m a (again q (fun v => ∃ l, l < k ∧ inv l v)) t else q .normal t

def Total (m : Model S Op C V) (o : Nat → C) (c : Tree Op) (q : Post S V)
    (s : S) (i : Nat) : Prop :=
  ∃ r : Done S V, q r.label r.state ∧
    ∃ bound, ∀ fuel, bound ≤ fuel → eval m o fuel c s i = some r

end Makoto.S1.Control
