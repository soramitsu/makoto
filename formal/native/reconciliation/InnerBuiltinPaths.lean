import InnerBuiltinCells
namespace NiuePay.InnerBuiltin
open InnerPaths OperandMachine OperandSites
open ExecutionWrites (Expr eval binary bit_test)
open InnerGuarded (noError)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
noncomputable section
variable {σ : Type}

def atFirst (e : Expr) (es : List Event) : Prop :=
  ∃ f tail, es = ⟨e,.raise f⟩::tail

def atSecond (e : Expr) (es : List Event) : Prop :=
  ∃ q f tail, es = ⟨q,.raise f⟩::tail ∧ atFirst e tail

def matchesPath (es : List Event) : Mode → Prop
  | .direct | .it => True
  | .sve => atSecond e13 es
  | .fp => atFirst e2326 es
  | .no15 => atFirst e766 es ∨ atFirst e1442 es
  | .vmov => atSecond e1338 es

def branch (m : Machine σ) (r : Registers) : Mode → Prop
  | .it => (r.aarch32 || ExecutionHelpers.supports false r.features) = true
  | .no15 | .vmov => m.lengths.passed = true
  | _ => True

theorem absent (m : Machine σ) (s t : Store σ) (es : List Event) (q : Expr)
    (h : atFirst q es) (ok : source m es s = .ok t) : holds m s false q = false := by
  obtain ⟨f,tail,rfl⟩ := h
  exact noError _ _ _ _ _ _ ok

theorem later (m : Machine σ) (s t : Store σ) (es : List Event) (q : Expr)
    (h : atSecond q es) (ok : source m es s = .ok t) : holds m s false q = false := by
  obtain ⟨x,f,tail,rfl,rest⟩ := h
  have no := noError _ _ _ _ _ _ ok
  exact absent m s t tail q rest (by simpa only [source,no,Bool.false_eq_true,↓reduceIte] using ok)

theorem required (m : Machine σ) (s t : Store σ) (es : List Event) (r : Registers)
    (word : m.lengths.word = r.word.toNat) (v : Mode) (path : matchesPath es v)
    (ok : source m es s = .ok t) (entered : branch m r v) : requires r v := by
  cases v with
  | direct => trivial
  | it => exact entered
  | sve =>
    intro bad
    have h := later _ _ _ _ _ path ok
    have z : (ExecutionOperands.slice ⟨22,2,by decide,by decide⟩ m.lengths.word).toNat = 0 :=
      by rw [word]; exact bad
    simp [holds,e13,e11,e12,eval,binary,frame,z] at h
  | fp =>
    intro bad
    have h := absent _ _ _ _ _ path ok
    have z : (ExecutionOperands.slice ⟨22,2,by decide,by decide⟩ m.lengths.word).toNat = 2 :=
      by rw [word]; exact bad
    simp [holds,e2326,e2254,e2325,e137,e2255,e13,e11,e12,e136,e123,e128,e0,
          eval,binary,frame,z] at h
    exact h rfl
  | no15 =>
    intro bad
    change m.lengths.passed = true at entered
    have z : (ExecutionOperands.slice ⟨8,4,by decide,by decide⟩ m.lengths.word).toNat = 15 :=
      by rw [word]; exact bad
    rcases path with a|b
    · have h := absent _ _ _ _ _ a ok
      simp [holds,e766,e765,e764,e763,e216,e37,e212,eval,binary,frame,entered,z] at h
    · have h := absent _ _ _ _ _ b ok
      simp [holds,e1442,e1441,e1440,e1439,e216,e313,e212,eval,binary,frame,entered,z] at h
  | vmov =>
    intro bit bad
    change m.lengths.passed = true at entered
    have a : (ExecutionOperands.slice ⟨8,4,by decide,by decide⟩ m.lengths.word).toNat = 15 :=
      by rw [word]; exact bad
    have b : (ExecutionOperands.slice ⟨5,1,by decide,by decide⟩ m.lengths.word).toNat = 1 :=
      by rw [word]; exact bit
    have h := later _ _ _ _ _ path ok
    simp [holds,e1338,e1337,e1335,e103,e22,e1336,e216,e296,e212,
          eval,binary,frame,entered,a,b] at h

#print axioms absent
#print axioms later
#print axioms required
end
end NiuePay.InnerBuiltin
