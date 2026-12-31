import HostRegistryStacks

/-! Check spawn targets and lock callbacks once, including statements nested in
    loop heads and switch arms. A target must have an actual body. -/
namespace Makoto.S1.Cooperative.Network.Registry
set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 8192

variable {V : Type} {s : Pool V} {P Q : Nat → Prop} {c : Codes V}

open Schema
variable {p : Program} {C : Type} {cur : Raw.Cursor C} {f : Func} {code : Raw.Block}
    {stmt : Stmt} {a : Raw.Advice} {i : Nat}

def defined (p : Program) (i : Nat) := ((p.fns[i]?).bind Func.body).isSome

def scan (p : Program) : Nat → Raw.Block → Bool
  | 0, _ => false
  | k+1, code => code.all fun stmt => match stmt.kind with
    | .Spawn _ i _ | .WithLock _ _ i _ => defined p i
    | .If _ yes no => scan p k yes && scan p k no
    | .Switch _ arms => arms.all fun arm => scan p k arm.body
    | .While head _ _ _ body _ => scan p k head && scan p k body
    | _ => true

def checks (p : Program) (k : Nat) := p.fns.all fun f =>
  match f.body with
  | some code => scan p k code
  | none => true

def Clear (p : Program) (code : Raw.Block) := ∃ k, scan p k code = true

def Closed (p : Program) := ∀ (i : Nat) (f : Func) (code : Raw.Block), p.fns[i]? = some f → f.body = some code → Clear p code

theorem closed (k : Nat) (good : checks p k) : Closed p := by
  intro i f code atFn body
  have h := List.all_eq_true.mp good f (List.mem_of_getElem? atFn)
  exact ⟨k,by simpa [body] using h⟩

theorem definedAt : defined p i ↔ ∃ y, Raw.beginAt cur p i = some y := by
  simp only [defined,Option.isSome_iff_exists,Option.bind_eq_some_iff,Raw.beginAt,
    Option.bind_eq_bind,Option.pure_def,Option.some.injEq]
  grind

def Legal (p : Program) : Raw.Op → Prop
  | .enter body | .call _ _ _ body => Clear p body
  | .loop l => Clear p l.head ∧ Clear p l.body
  | _ => True

theorem callee (good : Closed p) (lock : Bool) : Legal p (Raw.invoke p a i lock) := by
  unfold Raw.invoke
  split
  · trivial
  · split
    · trivial
    · split
      · exact good _ _ _ (by assumption) (by assumption)
      · split <;> trivial

theorem inspected (good : Closed p) (ok : Clear p (stmt :: code)) (a : Raw.Advice) :
    Clear p code ∧ Legal p (Raw.plan p a stmt) ∧
      ∀ i, decode p stmt = .spawn i → defined p i := by
  obtain ⟨k,pass⟩ := ok
  cases k with
  | zero => simp [scan] at pass
  | succ k =>
    rw [scan,List.all_cons,Bool.and_eq_true] at pass
    refine ⟨⟨k+1,by rw [scan]; exact pass.2⟩,?_⟩
    have check := pass.1
    cases h : stmt.kind with
    | Spawn =>
      simp only [h] at check
      simp only [Raw.plan,decode,h,Op.spawn.injEq]
      exact ⟨by (repeat' split) <;> trivial,by rintro i rfl; exact check⟩
    | If =>
      simp only [h,Bool.and_eq_true] at check
      simp only [Raw.plan,decode,h]
      refine ⟨?_,by simp⟩
      split
      · trivial
      · split
        · exact ⟨k,check.1⟩
        · exact ⟨k,check.2⟩
    | While =>
      simp only [h,Bool.and_eq_true] at check
      simp only [Raw.plan,decode,h]
      exact ⟨⟨⟨k,check.1⟩,⟨k,check.2⟩⟩,by simp⟩
    | Switch =>
      simp only [h,List.all_eq_true] at check
      simp only [Raw.plan,decode,h]
      refine ⟨?_,by simp⟩
      split
      · trivial
      · split
        · exact ⟨k,check _ (List.mem_of_getElem? (by assumption))⟩
        · trivial
    | WithLock => simp only [Raw.plan,decode,h]; exact ⟨callee good _,by simp⟩
    | Call _ target =>
      cases target
      simp only [Raw.plan,decode,h]
      refine ⟨callee good _,?_⟩
      intro i
      (repeat' split) <;> simp
    | _ =>
      simp only [Raw.plan,decode,h]
      refine ⟨?_,by simp⟩
      first | trivial | (unfold Raw.atom; (repeat' split) <;> trivial) | split <;> trivial

#print axioms closed
#print axioms definedAt
#print axioms callee
#print axioms inspected
end Makoto.S1.Cooperative.Network.Registry
