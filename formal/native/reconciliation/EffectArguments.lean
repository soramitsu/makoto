import RemainingLengths

/-! Integer arguments at the call reached by either operand evaluator. -/
namespace NiuePay.EffectArguments
open OperandPlan OperandClosure OperandMachine OperandSites OperandCorpus
open ExecutionOperands ExecutionWrites
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
noncomputable section

inductive Param where
  | elements | regs | datasize | position | containers | elements_per_container | pairs
  deriving DecidableEq

def lower (p : Param) : Int := if p = .datasize then 1 else 0
def upper (p : Param) : Int := if p = .datasize then 2048 else 65535

def Safe (p : Param) (f : Formula) : Prop :=
  ∀ (x : Context) (readyF : ready x f),
    ∃ n : Int, OperandClosure.get false (bind x f readyF) = some (.number n) ∧
      lower p ≤ n ∧ n ≤ upper p

theorem scalar {l h : Nat} (p : Param) (x : Scalar.N l h) (ok : h < 2^63)
    (lo : lower p ≤ l) (hi : (h : Int) ≤ upper p) :
    ∃ n : Int, some (Scalar.number x ok).src = some (.number n) ∧
      lower p ≤ n ∧ n ≤ upper p := by
  have a := x.lower
  have b := x.upper
  exact ⟨x.src,rfl,by omega,by omega⟩

def limited (e : Expr) : Bool :=
  match e with
  | .num x => decide (0 ≤ x ∧ x ≤ 65535)
  | .bin .div (.num 64) (.bin .shl (.num 8) (.field _)) => true
  | _ => false

theorem limited_ok (s : Frame) (e : Expr) (good : limited e = true) :
    0 ≤ eval s false e ∧ eval s false e ≤ 65535 := by
  unfold limited at good
  split at good
  · simpa [eval] using good
  · rename_i f
    have pos : (0 : Int) < 8 * 2^(slice f s.word).toNat :=
      Int.mul_pos (by decide) (Int.pow_pos (by decide))
    simp only [eval,binary,Bool.false_eq_true,↓reduceIte,Int.toNat_natCast]
    have le : (64 : Int) / (8 * 2^(slice f s.word).toNat) ≤ 65535 := by
      apply (Int.ediv_le_iff_le_mul pos).mpr
      omega
    exact ⟨Int.ediv_nonneg (by decide) (by omega),le⟩
  · contradiction

theorem trace (t : Trace) (kind : t.kind = .integer)
    (small : t.events.all (fun w => limited w.value) = true) :
    Safe .elements (.writes t) := by
  intro x readyF
  obtain ⟨⟨i,n⟩,win⟩ := written x.frame t.start t.tail
  change winner x.frame t.events 0 = some (i,n) at win
  obtain ⟨w,mem,_,val⟩ := winning_write _ _ _ _ _ win
  have lim := limited_ok x.frame w.value (List.all_eq_true.mp small _ (List.mem_of_getElem? mem))
  rw [val] at lim
  refine ⟨n,?_,lim⟩
  change (observe x.frame false t).map Prod.snd = _
  change (!t.gated || x.frame.passed) = true at readyF
  simp [observe,guard,readyF,win,result,kind]

theorem position {x : Context} (row : List (Entry x)) (vs : List Scalar.Arg)
    (ok : call false row = some vs) (j : Nat) (item : Entry x)
    (hit : row[j]? = some item) :
    vs[j]? = OperandClosure.get false item := by
  induction row generalizing vs j with
  | nil => simp at hit
  | cons e es ih =>
    rw [call] at ok
    cases head : OperandClosure.get false e <;> simp [head] at ok
    cases tail : call false es <;> simp [tail] at ok
    subst vs
    cases j with
    | zero => simp at hit; subst item; exact head.symm
    | succ j => exact ih _ tail j (by simpa using hit)

theorem invoke_bound (x : Context) (p : Program) (h : admissible x p)
    (args : List Scalar.Arg) (vals : invoke x p h false = some args)
    (param : Param) (offset : Nat) (f : Formula)
    (found : p.2[offset]? = some f) (safe : Safe param f) :
    ∃ n : Int, args[offset]? = some (.number n) ∧ lower param ≤ n ∧ n ≤ upper param := by
  let y := install x p.1 h.choose
  have mem : f ∈ p.2 := List.mem_of_getElem? found
  let item := bind y f (h.choose_spec _ mem)
  have atIndex : (entries y p.2 h.choose_spec)[offset]? = some item := by
    simp only [entries,List.getElem?_map,List.getElem?_attach,found]
    rfl
  obtain ⟨n,agree,lim⟩ := safe y (h.choose_spec _ mem)
  exact ⟨n,(position _ _ vals _ item atIndex).trans agree,lim⟩

theorem argument (site : Site) (r : Registers) (ok : atCall site r)
    (c : Bool) (args : List Scalar.Arg) (hit : evaluate site r ok c = some (.invoke args))
    (param : Param) (offset : Nat) (f : Formula) (found : site.program.2[offset]? = some f)
    (safe : Safe param f) :
    ∃ n : Int, args[offset]? = some (.number n) ∧ lower param ≤ n ∧ n ≤ upper param := by
  obtain ⟨_,same⟩ := both site r ok
  have run := ((same false).trans (same c).symm).trans hit
  unfold evaluate at run
  split at run
  · rename_i yes
    have lhs := (ok (Option.some.inj ((gate site r false).symm.trans yes))).lhs
    let p := context OperandEntry.sail false r
    change Option.map Effect.invoke (invoke p site.program lhs false) = some (.invoke args) at run
    apply invoke_bound p site.program lhs args _ param offset f found safe
    cases q : invoke p site.program lhs false <;> simp [q] at run
    rw [run]
  · split at run <;> cases run

#print axioms scalar
#print axioms limited_ok
#print axioms trace
#print axioms position
#print axioms invoke_bound
#print axioms argument
end
end NiuePay.EffectArguments
