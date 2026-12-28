import HostCodecExamples
import HostDeclared

/-! Both byte round trips. The free indices in these templates are checked
    against the actual binders, including their mathematical integer type. -/
namespace Makoto.S1.HostReserve.VC.Package.Codec
open Schema Raw Full Raw.Full.Goal ExampleGoals
set_option autoImplicit false
set_option maxHeartbeats 3000000

abbrev x := v 0 .MathInt
abbrev y := v 1 .MathInt
abbrev pack (x y : Term) := Term.bin .add x (.bin .mul (.int 256) y)
abbrev rem (x : Term) := Term.bin .mod x (.int 256)
abbrev quot (x : Term) := Term.bin .div x (.int 256)
abbrev digit (x : Term) := Term.bin .and (.bin .le (.int 0) x) (.bin .lt x (.int 256))
abbrev bounds := Term.bin .and (digit x) (digit y)
abbrev readAt (i : Int) := Term.get .MathInt (enc x) (.int i)
abbrev one : List Term := [
  index (enc x) 0,index (enc x) 1,
  same (pack (rem x) (quot x)) x,same (dec (readAt 0) (readAt 1)) x]
abbrev two (t : Schema.Ty) : List Term := [
  same (rem (pack x y)) x,same (quot (pack x y)) y,
  same (enc (dec x y)) (.node t .list (.cons x (.cons y .nil)))]

def resultTy : Term → Schema.Ty
  | .bin .eq _ (.node t _ _) => t
  | _ => .Unit

def math (g : Obligation) (i : Nat) :=
  g.binders.any fun u => decide (u.id = i ∧ u.ty = .MathInt)

def declaration (g : Obligation) : Bool :=
  decide (g.claim = .bin .ne (.int 256) (.int 0)) ||
    (math g 0 && (decide (g.claim ∈ one) ||
      (math g 1 && decide (bounds ∈ g.hyps ∧ g.claim ∈ two (resultTy g.claim)))))

variable [m : Meaning] {p : Schema.Program} {g : Obligation}

omit [Meaning] in
theorem number {ρ : Valuation} (fit : ∀ u ∈ g.binders, Fit p false u.ty (ρ u.name)) {i : Nat}
    (yes : math g i = true) : ∃ n, ρ (.free i .MathInt) = .int n := by
  obtain ⟨u,mem,eq⟩ := List.any_eq_true.mp yes
  have h := fit u mem
  obtain ⟨id,ty⟩ := of_decide_eq_true eq
  simp only [Var.name,ty,id] at h
  generalize value : ρ (.free i .MathInt) = a at h
  cases h with
  | math => exact ⟨_,rfl⟩

theorem validDeclaration (eqs : Follows p m) (s : Specs p) (ok : declaration g = true) :
    g.Valid p := by
  intro ρ fit facts
  simp only [declaration,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  rcases ok with ne | ⟨mx,oneOf | ⟨my,pre,twoOf⟩⟩
  · rw [ne]
    change (Image.int 256 ≠ Image.int 0)
    simp [Image.int]
  · obtain ⟨n,h⟩ := number fit mx
    simp only [one,List.mem_cons,List.not_mem_nil,or_false] at oneOf
    rcases oneOf with e|e|e|e <;> rw [e] <;>
      simp [index,upper,enc,dec,same,readAt,x,v,pack,rem,quot,Term.valApp,
        h,encoded eqs s,decoded eqs s,numeric,nth,Int.emod_add_mul_ediv]
  · obtain ⟨n,h⟩ := number fit mx
    obtain ⟨k,j⟩ := number fit my
    have range := facts _ pre
    simp [bounds,digit,x,y,v,h,j] at range
    have first : (n + 256*k) % 256 = n := by omega
    have last : (n + 256*k) / 256 = k := by omega
    simp only [two,List.mem_cons,List.not_mem_nil,or_false] at twoOf
    rcases twoOf with e|e|e <;> rw [e] <;>
      simp [enc,dec,same,x,y,v,pack,rem,quot,Term.valApp,h,j,encoded eqs s,decoded eqs s,
        numeric,first,last]

def declarations (p : Schema.Program) :=
  (Law.lookup p 0 [0] Law.encodes && Law.lookup p 1 [0,1] Law.decodes) &&
  ((List.range p.specFns.length).all fun i =>
    (SpecQuestions.goals p i).any fun qs => qs.all fun q => declaration q.obligation) &&
  ((List.range p.lemmas.length).all fun i =>
    (LemmaQuestions.goals p i).any fun qs => qs.all declaration) &&
  examples p

theorem proved (eqs : Follows p m) (ok : declarations p = true) : Declarations p := by
  simp only [declarations,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨a,b⟩,specs⟩,lemmas⟩,ex⟩ := ok
  have s : Specs p := ⟨a,b⟩
  refine ⟨?_,?_,examplesValid eqs s ex⟩
  · intro i lt
    have answer := List.all_eq_true.mp specs i (List.mem_range.mpr lt)
    rw [Option.any_eq_true] at answer
    obtain ⟨qs,read,answers⟩ := answer
    exact ⟨qs,read,fun q mem => validDeclaration eqs s (List.all_eq_true.mp answers q mem)⟩
  · intro i lt
    have answer := List.all_eq_true.mp lemmas i (List.mem_range.mpr lt)
    rw [Option.any_eq_true] at answer
    obtain ⟨qs,read,answers⟩ := answer
    exact ⟨qs,read,fun q mem => validDeclaration eqs s (List.all_eq_true.mp answers q mem)⟩

def complete (bytes : List UInt8) : Option Schema.Program := do
  let p ← verify bytes
  guard (declarations p)
  return p

omit [Meaning] in
theorem certified {bytes : List UInt8} (ok : complete bytes = some p) :
    (∀ q, Raw.Represents bytes q ↔ q = p) ∧ (∃ m, Follows p m) ∧
    ∀ m, Follows p m → @Declarations m p ∧
      ∀ next, @AllGoals m p next ∧ @Correct m p next := by
  simp only [complete,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,read,_,accepted,rfl⟩ := ok
  obtain ⟨unique,model,core⟩ := fromBytes read
  exact ⟨unique,model,fun _ eqs => ⟨proved eqs accepted,core _ eqs⟩⟩

end Makoto.S1.HostReserve.VC.Package.Codec
