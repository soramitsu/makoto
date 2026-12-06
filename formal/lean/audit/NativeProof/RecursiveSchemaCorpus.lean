import audit.NativeProof.RecursiveSchemaModel

/-! Instances on declarations of the signed Norito corpus. The term trees are
transcribed from the emitted definitions of `m_payload.sf_groups` (quotient),
`m_frame.sf_word` (decrement through a let), `m_sha2.sf_zeroed` (interval),
`m_literal.sf_crc` (list prefix) and its callee `m_literal.sf_bits`
(decrement). Each is accepted by the modelled walk, so under the concrete
evaluator its equation has exactly one solution at the declared arity. Each
altered variant is rejected, and the equation of the altered quotient body has
no solution under the concrete evaluator. -/
namespace NativeProof.RecursiveSchemas
open Descent

def toTerms : List Term → Terms
  | [] => .nil
  | t :: ts => .cons t (toTerms ts)

def I (n : Int) : Term := .int n
def X (i : Nat) : Term := .var i
def bin (op : Op) (a b : Term) : Term := .infixE op a b
def lenT (x : Term) : Term := .app (.const "Makoto.Seq.len") (toTerms [x])
def getT (x i : Term) : Term := .app (.const "Makoto.Seq.get") (toTerms [x, i])
def subrangeT (x a b : Term) : Term := .app (.const "Makoto.Seq.subrange") (toTerms [x, a, b])
def opT (c : String) (xs : List Term) : Term := .app (.const c) (toTerms xs)
def callT (n : Name) (xs : List Term) : Term := .app (.specFn n) (toTerms xs)

/-- `∀ w, 0 ≤ w → w < bound → 0 ≤ data[w] ∧ data[w] ≤ 255`. -/
def bytes (w : Nat) (data bound : Term) : Term :=
  .quant w (bin .imp (bin .le (I 0) (X w)) (bin .imp (bin .lt (X w) bound)
    (bin .and (bin .le (I 0) (getT data (X w))) (bin .le (getT data (X w)) (I 255)))))

def accepted_of {own : Name} {m : Measure} {pids : List Nat} {body : Term}
    (h : (walk ⟨own, m, (start pids).2⟩ body 0 (start pids).1).isSome = true) :
    ∃ k st', walk ⟨own, m, (start pids).2⟩ body 0 (start pids).1 = some (k, st') := by
  cases hw : walk ⟨own, m, (start pids).2⟩ body 0 (start pids).1 with
  | none => simp [hw] at h
  | some p => exact ⟨p.1, p.2, rfl⟩

theorem not_admitted {own : Name} {m : Measure} {pids : List Nat} {body : Term}
    (h : (walk ⟨own, m, (start pids).2⟩ body 0 (start pids).1).isSome = false) :
    ¬Admitted own m pids body := by
  intro adm
  obtain ⟨k, st', ok⟩ := adm.accepted
  simp [ok] at h

/-! `m_payload.sf_groups`: `groups (v / 128)` under `v ≥ 0` and `¬ v < 128`. -/

def groupsName : Name := ⟨"payload", "groups"⟩

def groupsBody (d : Int) : Term :=
  .cond (some 2) (bin .ge (X 1) (I 0))
    (.cond (some 3) (bin .lt (X 1) (I 128)) (I 1) (bin .add (I 1) (callT groupsName [bin .div (X 1) (I d)])))
    (I 0)

theorem groups_admitted : Admitted groupsName (.scalar 0) [1] (groupsBody 128) :=
  ⟨by decide, by simp [groupsBody, Scoped, ScopedArgs, Fresh, scopeVars, callT, toTerms, bin, I, X],
    accepted_of (by decide)⟩

theorem groups_div1_rejected : ¬Admitted groupsName (.scalar 0) [1] (groupsBody 1) :=
  not_admitted (by decide)

/-! `m_frame.sf_word`: `word data at last` with `let last := count - 1`. -/

def wordName : Name := ⟨"frame", "word"⟩

def wordDom : Term :=
  bin .and (bytes 5 (X 1) (lenT (X 1)))
    (bin .and (bin .and (bin .le (I 0) (X 2)) (bin .and (bin .le (I 0) (X 3)) (bin .le (X 3) (I 8))))
      (bin .le (bin .add (X 2) (X 3)) (lenT (X 1))))

def wordBody (step : Op) : Term :=
  .cond (some 4) wordDom
    (.cond (some 6) (bin .eq (X 3) (I 0)) (I 0)
      (.letE 7 (bin step (X 3) (I 1))
        (opT "Makoto.bor" [.leaf, .leaf, callT wordName [X 1, X 2, X 7],
          bin .mod (bin .mul (getT (X 1) (bin .add (X 2) (X 7))) (opT "Makoto.pow2" [bin .mul (X 7) (I 8)]))
            (I 18446744073709551616)])))
    (I 0)

theorem word_admitted : Admitted wordName (.scalar 2) [1, 2, 3] (wordBody .sub) :=
  ⟨by decide, by simp [wordBody, wordDom, bytes, Scoped, ScopedArgs, Fresh, scopeVars, callT, opT, lenT, getT,
      toTerms, bin, I, X],
    accepted_of (by decide)⟩

theorem word_increment_rejected : ¬Admitted wordName (.scalar 2) [1, 2, 3] (wordBody .add) :=
  not_admitted (by decide)

/-! `m_sha2.sf_zeroed`: `zeroed block start (end - 1)` with the interval `end - start`. -/

def zeroedName : Name := ⟨"sha2", "zeroed"⟩

def zeroedDom (ordered : Bool) : Term :=
  bin .and (bin .and (bin .eq (lenT (X 1)) (I 64)) (bytes 5 (X 1) (I 64)))
    (if ordered then bin .and (bin .le (I 0) (X 2)) (bin .and (bin .le (X 2) (X 3)) (bin .le (X 3) (I 64)))
     else bin .and (bin .le (I 0) (X 2)) (bin .le (X 3) (I 64)))

def zeroedBody (ordered : Bool) : Term :=
  .cond (some 4) (zeroedDom ordered)
    (.cond (some 6) (bin .eq (X 3) (X 2)) (X 1)
      (opT "Makoto.Seq.update" [callT zeroedName [X 1, X 2, bin .sub (X 3) (I 1)], bin .sub (X 3) (I 1), I 0]))
    (.opaqueN .nil)

theorem zeroed_admitted : Admitted zeroedName (.interval 2 1) [1, 2, 3] (zeroedBody true) :=
  ⟨by decide, by simp [zeroedBody, zeroedDom, bytes, Scoped, ScopedArgs, Fresh, scopeVars, callT, opT, lenT,
      getT, toTerms, bin, I, X],
    accepted_of (by decide)⟩

/-- Without `start ≤ end` the interval has no proven nonnegative length. -/
theorem zeroed_unordered_rejected : ¬Admitted zeroedName (.interval 2 1) [1, 2, 3] (zeroedBody false) :=
  not_admitted (by decide)

/-! `m_literal.sf_crc` and its callee `m_literal.sf_bits`. -/

def crcName : Name := ⟨"literal", "crc"⟩
def bitsName : Name := ⟨"literal", "bits"⟩

def crcBody (first : Int) : Term :=
  .cond (some 2) (bytes 3 (X 1) (lenT (X 1)))
    (.cond (some 4) (bin .eq (lenT (X 1)) (I 0)) (I 65535)
      (.letE 5 (bin .sub (lenT (X 1)) (I 1))
        (callT bitsName [opT "Makoto.bxor" [.leaf, .leaf, callT crcName [subrangeT (X 1) (I first) (X 5)],
          bin .mul (getT (X 1) (X 5)) (I 256)], I 8])))
    (I 0)

theorem crc_admitted : Admitted crcName (.length 0) [1] (crcBody 0) :=
  ⟨by decide, by simp [crcBody, bytes, Scoped, ScopedArgs, Fresh, scopeVars, callT, opT, lenT, getT, subrangeT,
      toTerms, bin, I, X],
    accepted_of (by decide)⟩

/-- A suffix is not a prefix of the same list. -/
theorem crc_suffix_rejected : ¬Admitted crcName (.length 0) [1] (crcBody 1) :=
  not_admitted (by decide)

def bitsBody : Term :=
  .cond (some 3) (bin .and (bin .and (bin .le (I 0) (X 1)) (bin .le (X 1) (I 65535))) (bin .le (I 0) (X 2)))
    (.cond (some 4) (bin .eq (X 2) (I 0)) (X 1)
      (.letE 5 (callT bitsName [X 1, bin .sub (X 2) (I 1)])
        (.letE 6 (bin .mod (bin .mul (X 5) (I 2)) (I 65536))
          (.cond (some 7) (bin .ne (opT "Makoto.band" [.leaf, .leaf, X 5, I 32768]) (I 0))
            (opT "Makoto.bxor" [.leaf, .leaf, X 6, I 4129]) (X 6)))))
    (I 0)

theorem bits_admitted : Admitted bitsName (.scalar 1) [1, 2] bitsBody :=
  ⟨by decide, by simp [bitsBody, Scoped, ScopedArgs, Fresh, scopeVars, callT, opT, toTerms, bin, I, X],
    accepted_of (by decide)⟩

/-! One manually specified instance of the guarded unsigned sum of `sum.rs`,
written from its emitted template (`emitted_body`). The countdown walk admits
it with the list-length measure for the identities chosen here. `GuardedSums`
is a separate admission path that checks the Core body, carriers and
termination component itself. That every body it accepts has this shape,
invariance of the walk under renaming, and a correspondence with that
recognizer are not proved. -/

def sumName : Name := ⟨"m", "sum"⟩

def sumBody (first : Int) : Term :=
  .cond (some 2)
    (.quant 3 (bin .imp (bin .le (I 0) (X 3)) (bin .imp (bin .lt (X 3) (lenT (X 1)))
      (bin .and (bin .le (I 0) (getT (X 1) (X 3))) (bin .le (getT (X 1) (X 3)) (I 18446744073709551615))))))
    (.cond (some 4) (bin .eq (lenT (X 1)) (I 0)) (I 0)
      (bin .add (callT sumName [subrangeT (X 1) (I first) (bin .sub (lenT (X 1)) (I 1))])
        (getT (X 1) (bin .sub (lenT (X 1)) (I 1)))))
    (I 0)

theorem sum_admitted : Admitted sumName (.length 0) [1] (sumBody 0) :=
  ⟨by decide, by simp [sumBody, Scoped, ScopedArgs, Fresh, scopeVars, callT, lenT, getT, subrangeT, toTerms,
      bin, I, X],
    accepted_of (by decide)⟩

/-- Dropping the first element instead of the last is not a prefix. -/
theorem sum_suffix_rejected : ¬Admitted sumName (.length 0) [1] (sumBody 1) :=
  not_admitted (by decide)

/-! Meanings under the concrete semantics. -/

def DomainMeaning {V : Type} (S : Sem V) (ev : Eval V) (pids : List Nat) (w : Option Nat) (dom b dflt : Term)
    (ρ0 : Nat → V) : Prop :=
  ∃ go : List V → V,
    (∀ a, a.length = pids.length → go a = ev go (bindAll ρ0 pids a) (.cond w dom b dflt)) ∧
    (∀ g, (∀ a, a.length = pids.length → g a = ev g (bindAll ρ0 pids a) (.cond w dom b dflt)) →
      ∀ a, a.length = pids.length → g a = go a) ∧
    (∀ a, a.length = pids.length → S.holds (ev go (bindAll ρ0 pids a) dom) →
      go a = ev go (bindW S (bindAll ρ0 pids a) w) b) ∧
    (∀ a, a.length = pids.length → ¬S.holds (ev go (bindAll ρ0 pids a) dom) →
      go a = ev go (bindW S (bindAll ρ0 pids a) w) dflt)

theorem concrete_meaning {own : Name} {m : Measure} {pids : List Nat} {w : Option Nat} {dom b dflt : Term}
    (adm : Admitted own m pids (.cond w dom b dflt)) (T : Name → List Val → Val) :
    DomainMeaning (valSem T) (evalE own T) pids w dom b dflt (fun _ => default) :=
  admitted_domain (valSem T) (eval_laws own T) (eval_isLocal own T) (eval_cond own T) adm _

theorem groups_meaning (T : Name → List Val → Val) :
    DomainMeaning (valSem T) (evalE groupsName T) [1] (some 2) (bin .ge (X 1) (I 0))
      (.cond (some 3) (bin .lt (X 1) (I 128)) (I 1) (bin .add (I 1) (callT groupsName [bin .div (X 1) (I 128)])))
      (I 0) (fun _ => default) :=
  concrete_meaning groups_admitted T

theorem zeroed_meaning (T : Name → List Val → Val) :
    DomainMeaning (valSem T) (evalE zeroedName T) [1, 2, 3] (some 4) (zeroedDom true)
      (.cond (some 6) (bin .eq (X 3) (X 2)) (X 1)
        (opT "Makoto.Seq.update" [callT zeroedName [X 1, X 2, bin .sub (X 3) (I 1)], bin .sub (X 3) (I 1), I 0]))
      (.opaqueN .nil) (fun _ => default) :=
  concrete_meaning zeroed_admitted T

/-- Under the concrete evaluator the equation of this exact altered body
(divisor one; the recursive branch adds one) has no solution: at 200 it reads
`groups 200 = 1 + groups 200`. This is not a statement about every divisor-one
equation; `f n = f (n / 1)` has solutions. -/
theorem groups_div1_unsolvable (T : Name → List Val → Val) :
    ¬∃ go : List Val → Val, ∀ a : List Val, a.length = 1 →
      go a = evalE groupsName T go (bindAll (fun _ => default) [1] a) (groupsBody 1) := by
  intro ⟨go, eqn⟩
  have h := eqn [.int 200] rfl
  have asInt_int : ∀ n : Int, (Val.int n).asInt = n := fun _ => rfl
  simp [evalE, evalT, evalArgs, groupsBody, callT, toTerms, bin, I, X, bindAll, bindV, bindO, applyV, binopV,
    Val.holds, asInt_int] at h
  have := congrArg Val.asInt h
  rw [asInt_int] at this
  omega

/-! Composition on the pair `crc` over `bits`. -/

def bitsDecl : Decl := ⟨bitsName, [1, 2], bitsBody, some (.scalar 1)⟩
def crcDecl : Decl := ⟨crcName, [1], crcBody 0, some (.length 0)⟩

theorem crc_layered : Layered (valSem default) evalE [crcDecl, bitsDecl] := by
  refine .cons (.cons .nil (by simp) ?_ (eval_declOk bitsDecl _ rfl bits_admitted)) (by decide) ?_
    (eval_declOk crcDecl _ rfl crc_admitted)
  · intro T T' go ρ _
    apply eval_tables
    intro p hp ne
    simp [bitsDecl, bitsBody, calls, callsArgs, argCount, callT, opT, toTerms, bin, I, X] at hp
    rcases hp with rfl | rfl <;> simp [bitsDecl] at ne
  · intro T T' go ρ agree
    apply eval_tables
    intro p hp ne vs len
    simp [crcDecl, crcBody, bytes, calls, callsArgs, argCount, callT, opT, lenT, getT, subrangeT, toTerms, bin,
      I, X] at hp
    rcases hp with rfl | rfl
    · exact agree bitsDecl (by simp) vs (by simpa [bitsDecl] using len)
    · simp [crcDecl] at ne

theorem crc_program (ρ0 : Nat → Val) :
    (∃ T, Solves evalE ρ0 [crcDecl, bitsDecl] T) ∧
      ∀ T T', Solves evalE ρ0 [crcDecl, bitsDecl] T → Solves evalE ρ0 [crcDecl, bitsDecl] T' →
        AgreeOn [crcDecl, bitsDecl] T T' :=
  program_unique (valSem default) evalE ρ0 _ crc_layered

/-- The meaning of `bits` used by `crc` is the meaning of `bits` alone. -/
theorem crc_keeps_bits (ρ0 : Nat → Val) (T T' : Name → List Val → Val)
    (whole : Solves evalE ρ0 [crcDecl, bitsDecl] T) (alone : Solves evalE ρ0 [bitsDecl] T') :
    AgreeOn [bitsDecl] T T' :=
  callee_meaning (valSem default) evalE ρ0 [crcDecl] [bitsDecl] crc_layered T T' whole alone

end NativeProof.RecursiveSchemas
