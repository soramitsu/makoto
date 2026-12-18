import FlowLink
import FlowTriple

namespace Makoto.S1.Bridge.Total
open Emit

def Same (f : Proc) (old s : State) := ∀ i, i < f.arity → s i = old i

def Output (f : Proc) (old : State) (p : Path) (ρ : Env) (exit : Option Path) :
    Post State Int
  | t,.next => Typed f t ∧ Same f old t ∧ ∃ q σ, exit = some q ∧ Realizes q t σ ∧
      ∀ i, i < p.decls.length → ρ i = σ i
  | _,.ret v => exit = none ∧ post f old v
  | _,_ => False

def Models (ds : Table) (id : Nat) (f : Proc) (cmd : Stmt) :=
  ∀ {p : Cursor} {exit : Option Path} {u : Supply} {s old : State} {ρ : Env},
    run ds f cmd p = some (exit,u) → Proved u → Scoped p.path → Typed f s →
    Same f old s → Realizes p.path s ρ →
    Triple ds (code ds id f cmd) s (Output f old p.path ρ exit)

def Literal : Arg → Prop
  | .num n => wf n
  | _ => True

def Test (f : Proc) (a : Arg) := argKind f a = some true

def Static (ds : Table) (id : Nat) (f : Proc) : Stmt → Prop
  | .skip | .check .. => True
  | .put _ dst a => f.arity ≤ dst ∧ kind f dst = argKind f a ∧ Literal a
  | .binary _ dst op a b => f.arity ≤ dst ∧ kind f dst = some (outputKind op) ∧
      WordArg f a ∧ WordArg f b
  | .ret _ a => WordArg f a
  | .seq a b => Static ds id f a ∧ Static ds id f b
  | .call _ dst j args => f.arity ≤ dst ∧ priority ds j < priority ds id ∧
      (∃ g, ds[j]? = some (.proc g)) ∧ ∀ a ∈ args, WordArg f a
  | .branch _ test a b => Test f test ∧ Static ds id f a ∧ Static ds id f b
  | .loop _ h test _ rank b => Test f test ∧ (∃ i, rank = .reg i) ∧
      Static ds id f h ∧ Static ds id f b
  | .brk .. | .cont .. => False

def Snapshot (f : Proc) := ∀ {old s : State} {v : Int},
  Same f old s → post f s v → post f old v

theorem Same.set {f : Proc} {old s : State} {i : Nat} {v : Int}
    (h : Same f old s) (dst : f.arity ≤ i) : Same f old (Bridge.set s i v) := by
  intro j lt
  rw [Bridge.set,if_neg (by omega)]
  exact h _ lt

theorem tested {f : Proc} {s : State} {p : Path} {ρ : Env} {a : Arg} {v : Term}
    (typed : Typed f s) (real : Realizes p s ρ) (ok : Test f a)
    (readable : argument p a = some v) : good f s a true := by
  have init := (argument_value real readable).1
  refine ⟨init,ok,?_⟩
  cases a with
  | reg i =>
    obtain ⟨x,h⟩ := Option.isSome_iff_exists.mp init
    obtain ⟨b,k,fit⟩ := typed i x h
    change kind f i = some true at ok
    cases Option.some.inj (k.symm.trans ok)
    simpa [read,h] using fit
  | flag b => cases b <;> simp [read,fits]
  | num _ => simp [Test,argKind] at ok

theorem guarded {s : State} {p : Cursor} {ρ : Env} {a : Arg} {v : Term} {b : Bool}
    (real : Realizes p.path s ρ) (readable : argument p.path a = some v)
    (eq : read s a = if b then 1 else 0) :
    Realizes (p.learn [.eq v (.bool b)]).path s ρ := by
  refine ⟨real.1,?_,real.2.2⟩
  intro t m
  rcases List.mem_append.mp m with old|one
  · exact real.2.1 _ old
  · cases List.mem_singleton.mp one
    simp [Term.holds,Term.val,(argument_value real readable).2,eq]

end Makoto.S1.Bridge.Total
