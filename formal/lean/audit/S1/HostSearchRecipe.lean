import HostSearchModel
import HostArrayRecipe

/-! Some search obligations need the declared order predicate and the
    carrier of a binder. Check both before applying the semantic proof. -/
namespace Makoto.S1.Raw.Full.Goal.Search
open Schema ArrayRecipe
set_option autoImplicit false
set_option maxHeartbeats 1800000

abbrev u32 := Ty.Int .U32
abbrev usize := Ty.Int .Usize
abbrev opt := Ty.Option usize
abbrev bytes := Ty.Slice u32
abbrev mint := Ty.MathInt
abbrev bool := Ty.Bool
abbrev array := Ty.Array u32
def v (i : Nat) (ty : Schema.Ty) := Term.var (.free i ty)
def b (i : Nat) := Term.var (.bound i)
def list := v 0 bytes
def key := v 1 u32
def u (i : Nat) := v i usize
def o (i : Nat) := v i opt
def lt (x y : Term) := Term.bin .lt x y
def le (x y : Term) := Term.bin .le x y
def eq (x y : Term) := Term.bin .eq x y
def pos (x : Term) := le (.int 0) x
def within (x : Term) := Term.bin .and (pos x) (le x (.int 18446744073709551615))
def endpoint (x : Term) := Term.bin .and (pos x) (lt x list.len)
def between (x y z : Term) := Term.bin .and (le x y) (lt y z)
def ordered (x : Term) := Term.app 0 (.cons x .nil)
def get (xs i : Term) := Term.get u32 xs i
def someResult (x : Term) := Term.node opt .some (.cons x .nil)
def noResult := Term.node opt .none .nil
def result (arr k r : Term) := Term.pick opt (some 1) (some 1) r
  (.bin .and (lt (b 1) arr.len) (eq (get arr (b 1)) k))
  (.pick opt (some 0) none r (.all 3 mint (.bin .imp (between (.int 0) (b 3) arr.len)
    (.bin .ne (get arr (b 3)) k))) (.prop false))

def carriers (p : Schema.Program) (ρ : Valuation) (vs : List (Nat × Schema.Ty)) : Prop :=
  ∀ a ∈ vs, Fit p false a.2 (ρ (.free a.1 a.2))

structure Rule where
  hyps : List Term
  claim : Term
  vars : List (Nat × Schema.Ty)
  proof : ∀ [Meaning] (p : Schema.Program) (ρ : Valuation), Exact → carriers p ρ vars →
    Given p ρ hyps → claim.holds p ρ

def simple (hs : List Term) (c : Term)
    (ok : ∀ [Meaning] (p : Schema.Program) (ρ : Valuation), Given p ρ hs → c.holds p ρ) : Rule :=
  ⟨hs,c,[],fun p ρ _ _ => ok p ρ⟩

def here (a : Term) : Rule := simple [a] a fun _ _ h => h _ (by simp)

def check (r : Rule) (g : Obligation) : Bool :=
  decide (r.claim = g.claim) && (r.hyps.all fun h => decide (h ∈ g.hyps)) &&
  r.vars.all fun t => g.binders.any fun x => decide ((x.id,x.ty) = t)

theorem valid [Meaning] {p : Schema.Program} {r : Rule} {g : Obligation}
    (model : Exact) (ok : check r g = true) : g.Valid p := by
  intro ρ fit hs
  simp only [check,Bool.and_eq_true] at ok
  obtain ⟨⟨claim,hyps⟩,vars⟩ := ok
  rw [← of_decide_eq_true claim]
  apply r.proof p ρ model
  · intro a mem
    obtain ⟨x,found,eqn⟩ := List.any_eq_true.mp (List.all_eq_true.mp vars a mem)
    rw [← of_decide_eq_true eqn]
    exact fit x found
  · exact fun h mem => hs h (of_decide_eq_true (List.all_eq_true.mp hyps h mem))

def row : List Rule → List Obligation → Bool
  | [],[] => true
  | r::rs,g::gs => check r g && row rs gs
  | _,_ => false

def function (p : Schema.Program) (f : Func) (rs : List Rule) : Bool :=
  if f.body.isSome then (goals p f).any (row rs) else rs.isEmpty

def table (p : Schema.Program) (rs : List (List Rule)) : Bool :=
  decide (rs.length = p.fns.length) && p.fns.zipIdx.all fun (f,i) =>
    (rs[i]?).any (function p f)

theorem allRows [Meaning] {p : Schema.Program} (model : Exact) {rs : List Rule}
    {gs : List Obligation} (ok : row rs gs = true) : ∀ g ∈ gs, g.Valid p := by
  induction gs generalizing rs with
  | nil => simp
  | cons g gs ih =>
    cases rs with
    | nil => contradiction
    | cons r rs =>
      simp only [row,Bool.and_eq_true] at ok
      intro x inside
      rcases List.mem_cons.mp inside with rfl | rest
      · exact valid model ok.1
      · exact ih ok.2 x rest

theorem complete [Meaning] {p : Schema.Program} {rs : List (List Rule)}
    (model : Exact) (ok : table p rs = true) : Settled p := by
  intro i f index body
  have mem := List.mk_mem_zipIdx_iff_getElem?.mpr index
  have checked := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 (f,i) mem
  change (rs[i]?).any (function p f) = true at checked
  obtain ⟨rules,_,ok'⟩ := (Option.any_eq_true ..).mp checked
  simp only [function,body,ite_true] at ok'
  obtain ⟨gs,h,gok⟩ := (Option.any_eq_true ..).mp ok'
  exact ⟨gs,h,allRows model gok⟩

end Makoto.S1.Raw.Full.Goal.Search
