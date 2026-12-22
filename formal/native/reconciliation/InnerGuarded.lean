import PathRows
import InnerPlainRows

namespace NiuePay.InnerGuarded
open OperandPlan OperandMachine OperandSites OperandEntry InnerPlain InnerPaths
open ExecutionWrites (Trace Expr eval binary bit_test)
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 65536
noncomputable section
variable {σ : Type}

inductive Mode where
  | immh | imm3H | imm5 | it | simd
  deriving DecidableEq

def matchScalar (v : Mode) (s : Scalar.Shape) : Bool :=
  match h : s.guard with
  | .any =>
    let isWord : Bool := match (s.run (probe false) (by rw [h]; trivial)).src with
      | .word .. => true
      | _ => false
    simple s || (isWord && decide (v = .simd)) || (!isWord && decide (v = .it))
  | .immh => decide (v = .immh)
  | .imm3H => decide (v = .imm3H)
  | .imm5 => decide (v = .imm5)

theorem it (v : Mode) (yes : matchScalar v Scalar.Corpus.shape22 = true) : v = .it := by
  cases v <;> first | rfl | revert yes; decide +kernel

theorem simdCase (v : Mode) (yes : matchScalar v Scalar.Corpus.shape109 = true) : v = .simd := by
  cases v <;> first | rfl | revert yes; decide +kernel

def accepted (v : Mode) (g : Bool) : Formula → Bool
  | .scalar s => matchScalar v s
  | a => atom g a

def fits (v : Mode) (s : Site) :=
  s.program.1.all (fun p => localTrace s.gated p.t) && s.program.2.all (accepted v s.gated)

def permits (v : Mode) (r : Registers) := ∀ e : Scalar.Inputs, e.word = r.word.toNat →
    match v with
    | .immh => Scalar.admissible e .immh
    | .imm3H => Scalar.admissible e .imm3H
    | .imm5 => Scalar.admissible e .imm5
    | .it => (r.aarch32 || ExecutionHelpers.supports false r.features) = true
    | .simd => ∃ z, readVector r e z

theorem allow (v : Mode) (r : Registers) (yes : permits v r) (e : Scalar.Inputs)
    (eq : e.word = r.word.toNat) (s : Scalar.Shape) (ok : matchScalar v s = true) :
    Scalar.passes e s.guard = some true := by
  apply (Scalar.domain e _).mpr
  unfold matchScalar at ok
  split at ok <;> rename_i h <;> rw [h]
  · trivial
  all_goals
    have := of_decide_eq_true ok
    subst v
    exact yes e eq

theorem free (v : Mode) (s : Site) (r : Registers)
    (ok : fits v s = true) (permit : permits v r) : atCall s r := by
  intro yes
  simp only [fits,Bool.and_eq_true,List.all_eq_true] at ok
  have h (t : Trace) := traceReady s.gated r yes t
  have locals := fun p hp => h p.t (ok.1 p hp)
  have assigned := fun t ht => h t (ok.2 (.writes t) ht)
  have enter : admissible (context sail false r) s.program := by
    refine ⟨fun p hp => (locals p hp).1,?_⟩
    intro f hf
    have pass := ok.2 f hf
    cases f with
    | base | dimension => trivial
    | writes t => exact (assigned t hf).1
    | helper => contradiction
    | scalar shape => exact allow v r permit _ rfl shape pass
  refine ⟨enter,?_,?_,?_⟩
  · exact ⟨fun p hp => (locals p hp).2,fun t ht => (assigned t ht).2⟩
  · intro hs
    have := simdCase v (ok.2 _ hs)
    subst v
    exact permit _ rfl
  · intro hs
    have := it v (ok.2 _ hs)
    subst v
    exact permit {probe false with word := r.word.toNat} rfl


def first : Mode → Expr
  | .immh => e2426
  | .imm3H => e1320
  | .imm5 => e2290
  | .simd => e1792
  | .it => e0

def begins (v : Mode) (es : List Event) : Prop :=
  match v with
  | .it => True
  | .simd => ∃ f, es = [⟨e1792,.raise f⟩,⟨e32,.helper "AdvSIMDExpandImm" 1⟩]
  | _ => ∃ f tail, es = ⟨first v,.raise f⟩::tail

def Environment (m : Machine σ) (r : Registers) (v : Mode) : Prop :=
  m.lengths.word = r.word.toNat ∧
  match v with
  | .immh => True
  | .imm3H => m.lengths.passed = true
  | .imm5 => ∀ (s : Store σ) (x : BitVec 5), m.read s "lowest" [x.toNat] =
       ((Scalar.findSet false x).getD 5 : Nat)
  | .it => (r.aarch32 || ExecutionHelpers.supports false r.features) = true
  | .simd => ∀ s t, m.sail "AdvSIMDExpandImm" 1 s = .ok t →
      ∀ e : Scalar.Inputs, e.word = r.word.toNat → ∃ z, readVector r e z

theorem noError (m : Machine σ) (s t : Store σ) (x : Expr) (f : Fault) (tail : List Event)
    (h : source m (⟨x,.raise f⟩::tail) s = .ok t) : holds m s false x = false := by
  cases hit : holds m s false x
  · rfl
  · simp [source,hit,sourceAction] at h

theorem required (m : Machine σ) (s t : Store σ) (v : Mode) (es : List Event)
    (r : Registers) (shape : begins v es) (ok : source m es s = .ok t)
    (env : Environment m r v) : permits v r := by
  intro e word
  have eq : e.word = m.lengths.word := word.trans env.1.symm
  have other := env.2
  cases v with
  | it => exact other
  | simd =>
    obtain ⟨f,rfl⟩ := shape
    have h := noError _ _ _ _ _ _ ok
    have active : holds m s false e32 = true := rfl
    simp only [source,h,Bool.false_eq_true,↓reduceIte,active,sourceAction] at ok
    cases reply : m.sail "AdvSIMDExpandImm" 1 s with
    | ok next => exact other s next reply e word
    | thrown => simp [reply] at ok
  | immh =>
    obtain ⟨f,tail,rfl⟩ := shape
    have h := noError _ _ _ _ _ _ ok
    simp only [first,e2426,e2425,e35,holds,eval,binary,frame,bit_test,Bool.false_eq_true,
               ↓reduceIte] at h
    change Scalar.admissible e .immh
    simp only [Scalar.admissible,Scalar.field,eq]
    intro z
    simp [z] at h
  | imm3H =>
    obtain ⟨f,tail,rfl⟩ := shape
    have h := noError _ _ _ _ _ _ ok
    change m.lengths.passed = true at other
    simp [first,e1320,e212,e1319,e1318,e148,holds,eval,binary,frame,other] at h
    change Scalar.admissible e .imm3H
    simpa [Scalar.admissible,Scalar.field,eq] using h
  | imm5 =>
    obtain ⟨f,tail,rfl⟩ := shape
    have h := noError _ _ _ _ _ _ ok
    let x := (Scalar.field e 16 5 (by decide)).src
    have read := other s x
    simp only [first,e2290,e909,e2289,e95,holds,eval,binary,bit_test,Bool.false_eq_true,
               ↓reduceIte] at h
    change decide ((3:Int) < m.read s "lowest"
      [(ExecutionOperands.slice ⟨16,5,by decide,by decide⟩ m.lengths.word).toNat]) = false at h
    rw [← eq] at h
    change decide ((3:Int) < m.read s "lowest" [x.toNat]) = false at h
    rw [read,decide_eq_false_iff_not] at h
    exact (Scalar.low_all x).2.mp (by omega)


structure Ticket where
  decoder : String
  ordinal : Nat
  mode : Mode
  site : Site
  code : Code
  tested : fits mode site = true
  events : begins mode code.early

theorem available (x : Ticket) (m : Machine σ) (s t : Store σ) (r : Registers)
    (ok : source m x.code.early s = .ok t) (env : Environment m r x.mode) :
    atCall x.site r :=
  free x.mode x.site r x.tested (required m s t x.mode _ r x.events ok env)

theorem invoke (x : Ticket) (m : Machine σ) (s t : Store σ) (r : Registers)
    (ok : source m x.code.early s = .ok t) (env : Environment m r x.mode)
    (pass : passed x.site r = true) :
    ∃ vs, vs.length = x.site.program.2.length ∧ ∀ c,
      evaluate x.site r (available x m s t r ok env) c = some (.invoke vs) :=
  (reached _ _ (available x m s t r ok env) pass).1

#print axioms available
#print axioms invoke

#print axioms noError
#print axioms required

#print axioms it
#print axioms simdCase
#print axioms allow
#print axioms free
end
end NiuePay.InnerGuarded
