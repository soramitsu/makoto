import DataGoalGen
import DataLemmaDigitsCore

/-! Three instantiations in the linked payload writer. Each rule checks its
    complete conclusion and all of the premises used below. The numeric
    names are the free variables of the generated terms. -/
namespace Makoto.S1.Raw.Full.Goal.DigitLaw
open Schema
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

private def buf (i : Nat) : Term := .var (.free i (.Slice (.Int .U8)))
private def pos (i : Nat) : Term := .var (.free i (.Int .Usize))
private def wide (i : Nat) : Term := .var (.free i (.Int .U64))
private def oct (i : Nat) : Term := .var (.free i (.Int .U8))
private def add (x y : Term) : Term := .bin .add x y
private def amount := Term.bin .sub (pos 20) (pos 1)
private def cap (r : Int) (n : Term) : Term := .app 69 (.cons (.int r) (.cons n .nil))
private def written (s n : Term) (r marker : Int) : Term :=
  .app 70 (.cons s (.cons (pos 1) (.cons n (.cons (.int r) (.cons (.int marker) (.cons (wide 3) .nil))))))

private structure Rule where
  ints : List (Nat × IntTy)
  needed : List Term
  target : Term

private def fixed : Rule where
  ints := [(1,.Usize),(8,.Usize),(3,.U64)]
  needed := [(pos 1).range .Usize,(pos 8).range .Usize,written (buf 6) (pos 8) 256 0,
    (wide 7).eq (.bin .div (wide 3) (cap 256 (pos 8))),
    (pos 11).eq (add (pos 1) (pos 8)),(pos 12).eq (pos 11),(pos 12).lt (.len (buf 6)),
    (oct 13).eq (.bin .mod (wide 7) (.int 256)),(buf 14).eq (.set false (buf 6) (pos 12) (oct 13))]
  target := written (buf 14) (add (pos 8) (.int 1)) 256 0

private def compact : Rule where
  ints := [(1,.Usize),(3,.U64)]
  needed := [(pos 1).range .Usize,((pos 1).le (pos 20)).and ((pos 20).lt (add (pos 1) (pos 6))),
    written (buf 19) amount 128 128,(wide 21).eq (.bin .div (wide 3) (cap 128 amount)),
    (pos 24).eq (pos 20),(pos 24).lt (.len (buf 19)),
    (wide 25).eq (.word .band 64 false (wide 21) (.int 127)),(oct 26).eq (wide 25),
    (oct 27).eq (.word .bor 8 false (oct 26) (.int 128)),
    (buf 28).eq (.set false (buf 19) (pos 24) (oct 27))]
  target := written (buf 28) (add amount (.int 1)) 128 128

private def finish : Rule where
  ints := [(1,.Usize),(2,.Usize),(8,.Usize),(3,.U64)]
  needed := [(pos 2).range .Usize,(wide 3).range .U64,
    ((pos 2).le (.int 8)).and ((wide 3).lt (cap 256 (pos 2))),
    written (buf 6) (pos 8) 256 0,(pos 8).le (pos 2),
    (Term.var (.free 9 .Bool)).eq (.test false ((pos 8).lt (pos 2))),
    (Term.var (.free 9 .Bool)).eq .no]
  target := (Term.app 71 (.cons (buf 6) (.cons (pos 1) (.cons (pos 2) .nil)))).eq (wide 3)

private def check (g : Obligation) (r : Rule) : Bool :=
  decide (g.claim = r.target) && r.needed.all (fun h => decide (h ∈ g.hyps)) &&
  r.ints.all fun (i,t) => g.binders.any fun x => decide (x.name = .free i (.Int t))

def accepts (p : Program) (g : Obligation) : Bool :=
  recognized p && decide (g.cls = .lemmaLaw) && (check g fixed || check g compact || check g finish)

variable {p : Program} {g : Obligation} [m : Meaning]

private theorem checked {r : Rule} (ok : check g r = true)
    (proved : ∀ ρ : Valuation, (∀ i t, (i,t) ∈ r.ints → ∃ n, ρ (.free i (.Int t)) = .int n) →
      (∀ h ∈ r.needed, h.holds p ρ) → r.target.holds p ρ) : g.Valid p := by
  intro ρ fits facts
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.any_eq_true] at ok
  rw [ok.1.1]
  refine proved ρ (fun i t mem => ?_) fun h mem => facts h (ok.1.2 h mem)
  obtain ⟨x,bound,at'⟩ := ok.2 (i,t) mem
  have has := fits x bound
  unfold Var.name at at' has
  cases x
  simp only [Name.free.injEq] at at'
  obtain ⟨rfl,rfl⟩ := at'
  have numeric : ∀ d, Fit p false (.Int t) d → ∃ n, d = .int n := by
    intro d fit
    cases fit
    exact ⟨_,rfl⟩
  exact numeric _ has

private theorem fixedValid (laws : Laws m) (ok : check g fixed = true) : g.Valid p := by
  apply checked ok
  intro ρ typed hs
  obtain ⟨a,ra⟩ := typed 1 .Usize (by simp [fixed])
  obtain ⟨n,rn⟩ := typed 8 .Usize (by simp [fixed])
  obtain ⟨v,rv⟩ := typed 3 .U64 (by simp [fixed])
  simp only [fixed,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,
    Term.range,Term.eq,Term.lt,Term.le,Term.and,written,cap,add,buf,pos,wide,oct,ra,rn,rv,Term.holdsAnd,
    Term.holdsApp,Term.holdsLe,Term.holdsLt,Term.holdsEq,Term.valLen,Term.valApp,Term.valVar,
    Term.valCons,Term.valNil,Term.valBin,Term.valInt,Term.valSet,Image.childrenNode,Image.numInt,numeric] at hs ⊢
  obtain ⟨na,nn,d,q,u,w,lt,b,y⟩ := hs
  have a0 : 0 ≤ a := na.1
  obtain ⟨j,rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ n from nn.1)
  rw [laws.cap,Image.numInt] at q
  rw [w,u,Image.numInt] at lt
  rw [q,Image.numInt] at b
  rw [w,u,Image.numInt,b] at y
  rw [y,← Int.natCast_succ,laws.dig]
  simpa using extend (by decide : (0 : Int) ≤ 256) a0 lt ((laws.dig _ _ _ _ _ _).mp d)

private theorem compactValid (laws : Laws m) (ok : check g compact = true) : g.Valid p := by
  apply checked ok
  intro ρ typed hs
  obtain ⟨a,ra⟩ := typed 1 .Usize (by simp [compact])
  obtain ⟨v,rv⟩ := typed 3 .U64 (by simp [compact])
  simp only [compact,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,
    Term.range,Term.eq,Term.lt,Term.le,Term.and,written,cap,add,amount,buf,pos,wide,oct,ra,rv,Term.holdsAnd,
    Term.holdsApp,Term.holdsLe,Term.holdsLt,Term.holdsEq,Term.valLen,Term.valApp,Term.valVar,Term.valWord,
    Term.valCons,Term.valNil,Term.valBin,Term.valInt,Term.valSet,Image.childrenNode,Image.numInt,numeric] at hs ⊢
  obtain ⟨na,order,d,q,w,lt,b,c,k,y⟩ := hs
  have a0 : 0 ≤ a := na.1
  obtain ⟨j,sub⟩ := Int.eq_ofNat_of_zero_le (Int.sub_nonneg.mpr order.1)
  have address : (ρ (.free 20 (.Int .Usize))).num = a + j := by omega
  rw [sub] at d q ⊢
  rw [laws.cap,Image.numInt] at q
  rw [w,address] at lt
  rw [q,Image.numInt,lowSeven] at b
  rw [c,b,Image.numInt,marked] at k
  rw [w,address,k] at y
  rw [y,← Int.natCast_succ,laws.dig]
  exact extend (by decide) a0 lt ((laws.dig _ _ _ _ _ _).mp d)

private theorem finishValid (laws : Laws m) (ok : check g finish = true) : g.Valid p := by
  apply checked ok
  intro ρ typed hs
  obtain ⟨a,ra⟩ := typed 1 .Usize (by simp [finish])
  obtain ⟨n,rn⟩ := typed 2 .Usize (by simp [finish])
  obtain ⟨i,ri⟩ := typed 8 .Usize (by simp [finish])
  obtain ⟨v,rv⟩ := typed 3 .U64 (by simp [finish])
  simp only [finish,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,
    Term.range,Term.eq,Term.lt,Term.le,Term.and,written,cap,buf,pos,wide,ra,rn,ri,rv,Term.holdsAnd,
    Term.holdsApp,Term.holdsLe,Term.holdsLt,Term.holdsEq,Term.valApp,Term.valVar,Term.valTest,Term.no,
    Term.valCons,Term.valNil,Term.valNode,Term.valInt,Image.childrenNode,Image.numInt] at hs ⊢
  obtain ⟨nn,nv,size,d,le,branch,exit⟩ := hs
  have eq : i = n := by
    have ne : ¬i < n := by
      intro lt
      rw [branch] at exit
      simp [judged,lt,Image.bool] at exit
    omega
  subst i
  obtain ⟨j,rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ n from nn.1)
  rw [laws.cap,Image.numInt] at size
  rw [laws.le,readBack (show 0 ≤ v from nv.1) size.2 ((laws.dig _ _ _ _ _ _).mp d)]

theorem validFor (laws : Laws m) (ok : accepts p g = true) : g.Valid p := by
  rcases Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).2 with first | last
  · rcases Bool.or_eq_true_iff.mp first with one | two
    · exact fixedValid laws one
    · exact compactValid laws two
  · exact finishValid laws last

theorem valid (eqs : Follows p m) (ok : accepts p g = true) : g.Valid p :=
  validFor (ofFollows eqs (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1) ok

#print axioms valid
end Makoto.S1.Raw.Full.Goal.DigitLaw
