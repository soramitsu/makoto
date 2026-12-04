import audit.NativeProof.Radix
import Makoto.Proof.Seq

namespace NativeProof.RadixSyntax
abbrev Head := String × String

inductive Op where | add | sub | mul | div | mod | ge | gt | le | lt | eq | conj | imp | get
  deriving DecidableEq, Repr

/-- The rest of Ukehi's syntax can occur in an uninspected marked-domain
conjunct. It has an arbitrary interpretation in the current binder scope. -/
inductive E where
  | i (id : Nat) | s (id : Nat) | num (n : Int) | yes | no | other (tag : Nat)
  | len (s : E) | bin (o : Op) (a b : E) | ite (p a b : E) | allI (id : Nat) (p : E)
  | call1 (f : Head) (v : E) | call2 (f : Head) (r n : E)
  | call3 (f : Head) (s i v : E) | call6 (f : Head) (s i n b m v : E)
  deriving DecidableEq, Repr

inductive V where | z (i : Int) | ls (s : List Int) | p (truth : Prop)
def V.int : V → Int | .z i => i | _ => 0
def V.list : V → List Int | .ls s => s | _ => []
def V.holds : V → Prop | .p prop => prop | _ => False

structure Env where
  ints : Nat → Int
  seqs : Nat → List Int
structure World where
  call : Head → List V → V
  other : Nat → Env → V

noncomputable def interp (op : Op) (a b : V) : V := match op with
  | .add => .z (a.int+b.int) | .sub => .z (a.int-b.int) | .mul => .z (a.int*b.int)
  | .div => .z (a.int/b.int) | .mod => .z (a.int%b.int)
  | .le => .p (a.int≤b.int) | .lt => .p (a.int<b.int)
  | .ge => .p (a.int≥b.int) | .gt => .p (a.int>b.int) | .eq => .p (a.int=b.int)
  | .conj => .p (a.holds ∧ b.holds) | .imp => .p (a.holds → b.holds)
  | .get => .z (Makoto.Seq.get a.list b.int)

noncomputable def eval (w : World) (ρ : Env) : E → V
  | .i id => .z (ρ.ints id) | .s id => .ls (ρ.seqs id) | .num x => .z x
  | .yes => .p True | .no => .p False | .other t => w.other t ρ
  | .len s => .z (Makoto.Seq.len (eval w ρ s).list)
  | .bin op a b => interp op (eval w ρ a) (eval w ρ b)
  | .ite p a b => @ite _ (eval w ρ p).holds (Classical.propDecidable _) (eval w ρ a) (eval w ρ b)
  | .allI id p => .p (∀ x, (eval w {ρ with ints := fun j => if j=id then x else ρ.ints j} p).holds)
  | .call1 f a => w.call f [eval w ρ a]
  | .call2 f a b => w.call f [eval w ρ a,eval w ρ b]
  | .call3 f a b c => w.call f [eval w ρ a,eval w ρ b,eval w ρ c]
  | .call6 f a b c d e v => w.call f [eval w ρ a,eval w ρ b,eval w ρ c,eval w ρ d,eval w ρ e,eval w ρ v]

def wf (s : E) (j : Nat) (lo hi : Int) : E :=
  let i := E.i j
  let c := E.bin .get s i
  .allI j (.bin .imp (.bin .le (.num 0) i) (.bin .imp (.bin .lt i (.len s))
    (.bin .conj (.bin .le (.num lo) c) (.bin .le c (.num hi)))))

theorem wf_sem (w : World) (ρ : Env) (s j : Nat) (lo hi : Int) :
    (eval w ρ (wf (.s s) j lo hi)).holds ↔
      ∀ a, 0 ≤ a → a < Makoto.Seq.len (ρ.seqs s) →
        lo ≤ Makoto.Seq.get (ρ.seqs s) a ∧ Makoto.Seq.get (ρ.seqs s) a ≤ hi := by
  simp [wf,eval,interp,V.holds,V.int,V.list]

def conjunct (x : E) : E → Bool
  | t@(.bin .conj a b) => decide (t=x) || conjunct x a || conjunct x b
  | t => decide (t=x)

theorem conjunct_holds (w : World) (ρ : Env) (t x : E) (found : conjunct x t = true)
    (ok : (eval w ρ t).holds) : (eval w ρ x).holds := by
  induction t with
  | bin op a b ia ib =>
    cases op <;> simp only [conjunct,Bool.or_eq_true,decide_eq_true_eq] at found
    all_goals first | exact found ▸ ok | skip
    rcases found with (exactEq | l) | r
    · exact exactEq ▸ ok
    · exact ia l ok.1
    · exact ib r ok.2
  | _ => simp only [conjunct,decide_eq_true_eq] at found; exact found ▸ ok

end NativeProof.RadixSyntax
