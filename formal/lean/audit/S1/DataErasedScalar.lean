import DataErasedBytes

/-! A small independent decision procedure for unsigned zero tests.
    It checks each actual generated formula, including the additional
    lemma-law obligations which are not Ukehi assertion rows. -/
namespace Makoto.S1.Raw.Full.Goal.Erased
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

def zeroTest (g : Obligation) (x : Term) : Bool :=
  let yes := Term.bin .ge x (.int 1)
  let zero := x.eq (.int 0)
  let pos := Term.bin .gt x (.int 0)
  decide ((yes ∈ g.hyps ∨ zero.not ∈ g.hyps) ∧
      (g.claim = yes ∨ g.claim = pos ∨ g.claim = .bin .ne x (.int 0)) ∨
    yes.not ∈ g.hyps ∧ g.claim = zero ∨
    zero ∈ g.hyps ∧ g.claim = pos.not ∨
    g.claim = .bin .or zero pos)

def scalar (g : Obligation) :=
  decide (g.claim = Term.yes.eq Term.yes) ||
    g.binders.any fun v => decide (v.ty = .Int .U32 ∧ (Term.var v.name).range .U32 ∈ g.hyps) &&
      zeroTest g (.var v.name)

variable [Meaning] {p : Program} {g : Obligation}

theorem proved (ok : scalar g = true) : g.Valid p := by
  intro ρ fit hyps
  simp only [scalar,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  rcases ok with same|⟨v,mem,⟨ty,range⟩,test⟩
  · rw [same,Term.holdsEq]
  have bound := hyps _ range
  have hx := fit v mem
  rw [ty] at hx
  generalize val : ρ v.name = d at hx
  cases hx with
  | @int _ n _ =>
    have low : 0 ≤ n := by
      simp only [Term.range,Term.holdsAnd,Term.holdsLe,Term.valVar,val,Term.valInt,Image.numInt] at bound
      exact bound.1
    simp only [zeroTest,decide_eq_true_eq] at test
    rcases test with ⟨positive,claim⟩|⟨negative,rfl'⟩|⟨zero,notPos⟩|either
    · have pos : 0 < n := by
        rcases positive with yes|nz
        · have fact := hyps _ yes
          simp [val] at fact
          omega
        · have fact := hyps _ nz
          simp [Term.eq,val] at fact
          omega
      rcases claim with eq|eq|eq <;> rw [eq] <;> simp [val] <;> omega
    · have fact := hyps _ negative
      simp [val] at fact
      rw [rfl']
      simp [Term.eq,val]
      omega
    · have fact := hyps _ zero
      simp [Term.eq,val] at fact
      rw [notPos]
      simp [val,fact]
    · rw [either]
      simp [Term.eq,val]
      omega

theorem discharged {bs : List UInt8} {i fuel n : Nat} {f : Func} {gs : List Obligation}
    {s : Store} {Q : Store → Value → Prop} (L : Logic p f Q) {args : List Value}
    (made : generate bs i fuel = some (p,f,gs)) (ok : gs.all scalar = true)
    (good : Suits p f args) (pre : Requires p f args)
    (post : ∀ t v, Promises p f args t v → Q t v)
    (finite : L.tot = true → f.mayDiverge = false)
    (falls : ∀ vs, Less (size p f (inputs vs)) (size p f (inputs args)) → L.low vs)
    (within : ∀ code, f.body = some code → ∀ j ∈ calleesIn code, L.may j)
    (shape : typed p f s = true)
    (first : s.locals = args ++ List.replicate (f.locals.length - args.length) empty) :
    (∀ q, Raw.Represents bs q ↔ q = p) ∧ p.fns[i]? = some f ∧
    ∃ code, f.body = some code ∧ L.Go n [.block (machine.start code)] s :=
  fromBytes L made good pre post (fun g mem _ => proved (List.all_eq_true.mp ok g mem))
    finite falls within shape first

#print axioms proved
#print axioms discharged
end Makoto.S1.Raw.Full.Goal.Erased
