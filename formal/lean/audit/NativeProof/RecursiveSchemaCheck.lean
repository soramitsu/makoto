import audit.NativeProof.RecursiveSchemaDecl

/-! A decision procedure for the binder discipline `Scoped`, so that admission
of a concrete declaration is checked by evaluation. -/
namespace NativeProof.RecursiveSchemas
open Descent

def freshB (e v : List Nat) : Option Nat → Bool
  | none => true
  | some id => !(e.contains id) && !(v.contains id)

mutual
def scopedB : List Nat → List Nat → Term → Bool
  | e, v, .var id => e.contains id || v.contains id
  | e, v, .app h args => scopedB e v h && scopedArgsB e v args
  | e, v, .infixE _ a b => scopedB e v a && scopedB e v b
  | e, v, .not a => scopedB e v a
  | e, v, .opaque1 a => scopedB e v a
  | e, v, .opaque2 a b => scopedB e v a && scopedB e v b
  | e, v, .opaqueN xs => scopedArgsB e v xs
  | e, v, .quant b body => !(v.contains b) && scopedB e (b :: v) body
  | e, v, .letE b r body => scopedB e v r && !(v.contains b) && scopedB (b :: e) v body
  | e, v, .cond w g x y =>
    scopedB e v g && freshB e v w && scopedB e (scopeVars v w) x && scopedB e (scopeVars v w) y
  | e, v, .matchE s arms => scopedB e v s && scopedArmsB e v arms
  | _, _, .int _ => true
  | _, _, .leaf => true
  | _, _, .const _ => true
  | _, _, .specFn _ => true
  | _, _, .hole => true
def scopedArgsB : List Nat → List Nat → Terms → Bool
  | _, _, .nil => true
  | e, v, .cons t ts => scopedB e v t && scopedArgsB e v ts
def scopedArmsB : List Nat → List Nat → Arms → Bool
  | _, _, .nil => true
  | e, v, .cons b t rest => freshB e v b && scopedB e (scopeVars v b) t && scopedArmsB e v rest
end

theorem freshB_sound {e v : List Nat} {w : Option Nat} (h : freshB e v w = true) : Fresh e v w := by
  cases w with
  | none => trivial
  | some id => simp [freshB] at h; exact ⟨h.1, h.2⟩

mutual
theorem scopedB_sound : ∀ (e v : List Nat) (t : Term), scopedB e v t = true → Scoped e v t
  | e, v, .var id, h => by simpa [scopedB, Scoped] using h
  | e, v, .app hd args, h => by
    simp only [scopedB, Bool.and_eq_true] at h
    exact ⟨scopedB_sound e v hd h.1, scopedArgsB_sound e v args h.2⟩
  | e, v, .infixE _ a b, h => by
    simp only [scopedB, Bool.and_eq_true] at h
    exact ⟨scopedB_sound e v a h.1, scopedB_sound e v b h.2⟩
  | e, v, .not a, h => by
    simp only [scopedB] at h
    exact scopedB_sound e v a h
  | e, v, .opaque1 a, h => by
    simp only [scopedB] at h
    exact scopedB_sound e v a h
  | e, v, .opaque2 a b, h => by
    simp only [scopedB, Bool.and_eq_true] at h
    exact ⟨scopedB_sound e v a h.1, scopedB_sound e v b h.2⟩
  | e, v, .opaqueN xs, h => by
    simp only [scopedB] at h
    exact scopedArgsB_sound e v xs h
  | e, v, .quant b body, h => by
    simp only [scopedB, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine ⟨?_, scopedB_sound e (b :: v) body h.2⟩
    simpa using h.1
  | e, v, .letE b r body, h => by
    simp only [scopedB, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine ⟨scopedB_sound e v r h.1.1, ?_, scopedB_sound (b :: e) v body h.2⟩
    simpa using h.1.2
  | e, v, .cond w g x y, h => by
    simp only [scopedB, Bool.and_eq_true] at h
    exact ⟨scopedB_sound e v g h.1.1.1, freshB_sound h.1.1.2, scopedB_sound e _ x h.1.2,
      scopedB_sound e _ y h.2⟩
  | e, v, .matchE s arms, h => by
    simp only [scopedB, Bool.and_eq_true] at h
    exact ⟨scopedB_sound e v s h.1, scopedArmsB_sound e v arms h.2⟩
  | _, _, .int _, _ => trivial
  | _, _, .leaf, _ => trivial
  | _, _, .const _, _ => trivial
  | _, _, .specFn _, _ => trivial
  | _, _, .hole, _ => trivial
theorem scopedArgsB_sound : ∀ (e v : List Nat) (ts : Terms), scopedArgsB e v ts = true → ScopedArgs e v ts
  | _, _, .nil, _ => trivial
  | e, v, .cons t ts, h => by
    simp only [scopedArgsB, Bool.and_eq_true] at h
    exact ⟨scopedB_sound e v t h.1, scopedArgsB_sound e v ts h.2⟩
theorem scopedArmsB_sound : ∀ (e v : List Nat) (arms : Arms), scopedArmsB e v arms = true → ScopedArms e v arms
  | _, _, .nil, _ => trivial
  | e, v, .cons b t rest, h => by
    simp only [scopedArmsB, Bool.and_eq_true] at h
    exact ⟨freshB_sound h.1.1, scopedB_sound e _ t h.1.2, scopedArmsB_sound e v rest h.2⟩
end

/-- Admission of a concrete declaration, decided by evaluation. -/
theorem admit {own : Name} {m : Measure} {pids : List Nat} {body : Term}
    (nd : pids.Nodup) (sc : scopedB pids pids body = true)
    (ok : (walk ⟨own, m, (start pids).2⟩ body 0 (start pids).1).isSome = true) :
    Admitted own m pids body := by
  refine ⟨nd, scopedB_sound _ _ _ sc, ?_⟩
  cases hw : walk ⟨own, m, (start pids).2⟩ body 0 (start pids).1 with
  | none => simp [hw] at ok
  | some p => exact ⟨p.1, p.2, rfl⟩

theorem reject {own : Name} {m : Measure} {pids : List Nat} {body : Term}
    (h : (walk ⟨own, m, (start pids).2⟩ body 0 (start pids).1).isSome = false) :
    ¬Admitted own m pids body := by
  intro adm
  obtain ⟨k, st', ok⟩ := adm.accepted
  simp [ok] at h

/-! The binder check of `binder-scope.patch` (`Descent::enter`, `leave` and the
let test against `scope`), active when `binderScope` holds. `e` holds the
parameters and enclosing let binders (the Rust `env`), `v` the enclosing
quantifier, witness and pattern binders (the Rust `scope`). A quantifier or
let binder must not be in `v`; the walk compares it with `e` itself
(`quantifierCollision`, `letCollision`). A witness or pattern binder must be in
neither. The check adds failures only and leaves the keys, facts, budget and
call count of the walk unchanged, so it is stated beside `walk`. The Rust
version runs it during the walk. That the two orders accept the same terms is
read from the source, not proved. -/
mutual
def ancestorsB : List Nat → List Nat → Term → Bool
  | e, v, .app h args => (!fallbackHead || ancestorsB e v h) && ancestorsArgsB e v args
  | e, v, .infixE _ a b => ancestorsB e v a && ancestorsB e v b
  | e, v, .not a => ancestorsB e v a
  | e, v, .opaque1 a => ancestorsB e v a
  | e, v, .opaque2 a b => ancestorsB e v a && ancestorsB e v b
  | e, v, .opaqueN xs => ancestorsArgsB e v xs
  | e, v, .quant b body => !(v.contains b) && (!quantifierBody || ancestorsB e (b :: v) body)
  | e, v, .letE b r body => ancestorsB e v r && !(v.contains b) && ancestorsB (b :: e) v body
  | e, v, .cond w g x y =>
    ancestorsB e v g && freshB e v w && ancestorsB e (scopeVars v w) x && ancestorsB e (scopeVars v w) y
  | e, v, .matchE s arms => ancestorsB e v s && ancestorsArmsB e v arms
  | _, _, .var _ => true
  | _, _, .int _ => true
  | _, _, .leaf => true
  | _, _, .const _ => true
  | _, _, .specFn _ => true
  | _, _, .hole => true
def ancestorsArgsB : List Nat → List Nat → Terms → Bool
  | _, _, .nil => true
  | e, v, .cons t ts => ancestorsB e v t && ancestorsArgsB e v ts
def ancestorsArmsB : List Nat → List Nat → Arms → Bool
  | _, _, .nil => true
  | e, v, .cons b t rest => freshB e v b && ancestorsB e (scopeVars v b) t && ancestorsArmsB e v rest
end

/-- Acceptance of an emitted body by the modeled countdown walk, with the
binder check when the pinned Rust text has it. -/
def accepts (own : Name) (m : Measure) (pids : List Nat) (body : Term) : Bool :=
  (walk ⟨own, m, (start pids).2⟩ body 0 (start pids).1).isSome && (!binderScope || ancestorsB pids [] body)

theorem freshB_of_fresh {e v v' : List Nat} (sub : ∀ x, x ∈ v' → x ∈ v) :
    ∀ {w : Option Nat}, Fresh e v w → freshB e v' w = true
  | none, _ => rfl
  | some id, h => by
    have h2 : id ∉ v' := fun hm => h.2 (sub _ hm)
    simp [freshB, h.1, h2]

theorem scopeVars_sub {v v' : List Nat} (sub : ∀ x, x ∈ v' → x ∈ v) (w : Option Nat) :
    ∀ x, x ∈ scopeVars v' w → x ∈ scopeVars v w := by
  intro x hx
  cases w with
  | none => exact sub x hx
  | some id =>
    rcases List.mem_cons.1 hx with rfl | hx
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (sub x hx)

mutual
/-- A term satisfying `Scoped` passes the binder check, also against fewer
enclosing scoped binders. -/
theorem ancestors_of_scoped : ∀ (e v v' : List Nat) (t : Term), Scoped e v t →
    (∀ x, x ∈ v' → x ∈ v) → ancestorsB e v' t = true
  | _, _, _, .var _, _, _ => rfl
  | e, v, v', .app hd args, h, sub => by
    have h1 := ancestors_of_scoped e v v' hd h.1 sub
    have h2 := ancestorsArgs_of_scoped e v v' args h.2 sub
    simp [ancestorsB, h1, h2]
  | e, v, v', .infixE _ a b, h, sub => by
    simp [ancestorsB, ancestors_of_scoped e v v' a h.1 sub, ancestors_of_scoped e v v' b h.2 sub]
  | e, v, v', .not a, h, sub => by
    simpa [ancestorsB] using ancestors_of_scoped e v v' a h sub
  | e, v, v', .opaque1 a, h, sub => by
    simpa [ancestorsB] using ancestors_of_scoped e v v' a h sub
  | e, v, v', .opaque2 a b, h, sub => by
    simp [ancestorsB, ancestors_of_scoped e v v' a h.1 sub, ancestors_of_scoped e v v' b h.2 sub]
  | e, v, v', .opaqueN xs, h, sub => by
    simpa [ancestorsB] using ancestorsArgs_of_scoped e v v' xs h sub
  | e, v, v', .quant b body, h, sub => by
    have hb : b ∉ v' := fun hm => h.1 (sub _ hm)
    have ih := ancestors_of_scoped e (b :: v) (b :: v') body h.2 (scopeVars_sub sub (some b))
    simp [ancestorsB, hb, ih]
  | e, v, v', .letE b r body, h, sub => by
    have hb : b ∉ v' := fun hm => h.2.1 (sub _ hm)
    simp [ancestorsB, hb, ancestors_of_scoped e v v' r h.1 sub,
      ancestors_of_scoped (b :: e) v v' body h.2.2 sub]
  | e, v, v', .cond w g x y, h, sub => by
    simp [ancestorsB, ancestors_of_scoped e v v' g h.1 sub, freshB_of_fresh sub h.2.1,
      ancestors_of_scoped e _ _ x h.2.2.1 (scopeVars_sub sub w),
      ancestors_of_scoped e _ _ y h.2.2.2 (scopeVars_sub sub w)]
  | e, v, v', .matchE s arms, h, sub => by
    simp [ancestorsB, ancestors_of_scoped e v v' s h.1 sub, ancestorsArms_of_scoped e v v' arms h.2 sub]
  | _, _, _, .int _, _, _ => rfl
  | _, _, _, .leaf, _, _ => rfl
  | _, _, _, .const _, _, _ => rfl
  | _, _, _, .specFn _, _, _ => rfl
  | _, _, _, .hole, _, _ => rfl
theorem ancestorsArgs_of_scoped : ∀ (e v v' : List Nat) (ts : Terms), ScopedArgs e v ts →
    (∀ x, x ∈ v' → x ∈ v) → ancestorsArgsB e v' ts = true
  | _, _, _, .nil, _, _ => rfl
  | e, v, v', .cons t ts, h, sub => by
    simp [ancestorsArgsB, ancestors_of_scoped e v v' t h.1 sub, ancestorsArgs_of_scoped e v v' ts h.2 sub]
theorem ancestorsArms_of_scoped : ∀ (e v v' : List Nat) (arms : Arms), ScopedArms e v arms →
    (∀ x, x ∈ v' → x ∈ v) → ancestorsArmsB e v' arms = true
  | _, _, _, .nil, _, _ => rfl
  | e, v, v', .cons b t rest, h, sub => by
    simp [ancestorsArmsB, freshB_of_fresh sub h.1, ancestors_of_scoped e _ _ t h.2.1 (scopeVars_sub sub b),
      ancestorsArms_of_scoped e v v' rest h.2.2 sub]
end

/-- The binder check rejects no body that satisfies the hypotheses of the
declaration theorems. -/
theorem admitted_accepts {own : Name} {m : Measure} {pids : List Nat} {body : Term}
    (adm : Admitted own m pids body) : accepts own m pids body = true := by
  obtain ⟨k, st', ok⟩ := adm.accepted
  have hb := ancestors_of_scoped pids pids [] body adm.binders (fun _ h => nomatch h)
  simp [accepts, ok, hb]

/-- A declaration of a generated corpus. -/
structure Entry where
  name : Name
  measure : Measure
  pids : List Nat
  body : Term

def Entry.Admitted (d : Entry) : Prop :=
  NativeProof.RecursiveSchemas.Admitted d.name d.measure d.pids d.body

end NativeProof.RecursiveSchemas
