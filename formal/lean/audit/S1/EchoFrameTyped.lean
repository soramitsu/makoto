import EchoFramePost
import EchoFrameChecked

/-! The checked frame code returns the first in-window LF position plus one.
    If no LF occurs, reaching the limit takes precedence over waiting. -/
namespace Makoto.S1.Raw.Full.Goal.EchoFrameInput
open Schema
set_option autoImplicit false
set_option maxHeartbeats 3000000

def expected (xs : List Int) (limit : Nat) : Nat :=
  if xs.idxOf 10 < min limit xs.length then xs.idxOf 10 + 1
  else if limit ≤ xs.length then 18446744073709551615 else 0

private theorem atIndex (xs : List Int) (h : xs.idxOf 10 < xs.length) :
    xs.getD (xs.idxOf 10) 0 = 10 := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    by_cases same : x = 10
    · simp [same]
    simp [List.idxOf_cons,cond_eq_ite,same] at h ⊢
    simpa using ih h

private theorem earliest (xs : List Int) (j : Nat) (h : xs.getD j 0 = 10) :
    xs.idxOf 10 ≤ j := by
  induction xs generalizing j with
  | nil => simp at h
  | cons x xs ih =>
    by_cases same : x = 10
    · simp [same]
    cases j with
    | zero => simp [same] at h
    | succ j =>
      simp [List.idxOf_cons,cond_eq_ite,same]
      exact ih j (by simpa using h)

/-- The six postconditions determine the answer, including the edge
    where a delimiter at the last possible offset yields usize.max. -/
theorem exactResult {xs : List Int} {limit : Nat} {n : Int}
    (maxLimit : limit < 2^64) (range : Data.inRange .Usize n = true) (post : Framed xs limit n) :
    n = expected xs limit := by
  simp [Data.inRange,Data.signed,Data.bits] at range
  unfold Framed Makoto.Seq.len at post
  obtain ⟨bound,_,wait,full,endsLF,first⟩ := post
  have lower (hn : 0 < n) (small : n < 18446744073709551615) :
      (xs.idxOf 10 : Int) < n := by
    have q := endsLF ⟨hn,small⟩
    rw [Makoto.Seq.get,if_pos (by omega)] at q
    have := earliest xs (n-1).toNat q
    omega
  unfold expected
  split
  · rename_i before
    have found : Makoto.Seq.get xs (xs.idxOf 10) = 10 := by
      simpa [Makoto.Seq.get] using atIndex xs (by omega)
    have must := first (xs.idxOf 10) (by omega) (by omega)
    have prior : ¬ (n = 0 ∨ (xs.idxOf 10 : Int) + 1 < n) :=
      fun early => must ⟨by omega,early⟩ found
    by_cases edge : n = 18446744073709551615
    · omega
    have := lower (by omega) (by omega)
    omega
  · have ends : n = 0 ∨ n = 18446744073709551615 := by
      apply Classical.byContradiction
      intro bad
      have := lower (by omega) (by omega)
      omega
    split <;> omega

#print axioms exactResult

def verified (bs : List UInt8) : Bool :=
  (EchoModel.decode bs).any fun p =>
    (p.fns[20]?.any fun f => check p f && contract f.ensures) &&
      EchoRows.selected EchoRows.Frame.allRows p 20

/-- For every typed input there is a sufficient budget. The returned
    number, postcondition and execution evidence concern the original
    program, with the actual body and an arbitrary input stream. -/
theorem total {bs : List UInt8} (ok : verified bs = true) :
    ∃ p f code, (∀ q, Represents bs q ↔ q = p) ∧ p.fns[20]? = some f ∧
      f.body = some code ∧ (∃ m, Follows p m) ∧ ∀ [m : Meaning], Follows p m →
        ∀ (xs : List Int) (limit : Nat), EchoParse.Bytes xs → xs.length < 2^64 →
          limit < 2^64 → ∀ input,
          ∃ depth steps, ∀ b : Budget, depth ≤ b.depth → steps ≤ b.steps →
            ∀ fuel, rank b (⟨Raw.start machine 20 code,[],0⟩ : Config Window) < fuel →
              ∃ out, Calls.enter p 20 (args xs limit) b fuel input = .success out ∧
                out.value = number (expected xs limit) .Usize ∧
                Promises p f (args xs limit) out.memory.live.store out.value ∧
                Calls.Ensures p 20 (args xs limit) b fuel out input := by
  obtain ⟨p,read,tests⟩ := (Option.any_eq_true ..).mp ok
  obtain ⟨entry,rows⟩ := Bool.and_eq_true_iff.mp tests
  have pass : EchoRows.verifySelected EchoRows.Frame.allRows bs 20 = true :=
    (Option.any_eq_true ..).mpr ⟨p,read,rows⟩
  obtain ⟨q,f,code,_,repr,slot,body,finite,_,_,model,valid⟩ := EchoRows.Frame.certified pass
  have decoded : decodeAll bs = some p := by
    simpa only [EchoModel.decode,decodeAll,decodeAt,packQuickEq] using read
  have eq := (repr p).mp (represents decoded)
  subst q
  rw [slot,Option.any_some] at entry
  obtain ⟨decl,clauses⟩ := Bool.and_eq_true_iff.mp entry
  refine ⟨p,f,code,repr,slot,body,model,?_⟩
  intro m follows xs limit bytes size small input
  obtain ⟨admissible,pre⟩ := ready decl bytes size small
  obtain ⟨depth,steps,runs⟩ :=
    (valid follows).2 20 rfl f code slot body finite _ admissible pre input
  refine ⟨depth,steps,fun b deep long fuel enough => ?_⟩
  obtain ⟨out,done,post,ensured⟩ := runs b deep long fuel enough
  refine ⟨out,done,?_,post,ensured⟩
  obtain ⟨g,_,_,_,start,_,_,_,_,_,fitsOut,_⟩ := Calls.ensured done
  obtain ⟨_,same,_⟩ := start
  rw [slot] at same
  cases same
  have typed := Static.fitsHas fitsOut
  rw [(signature decl).2] at typed
  generalize hv : out.value = v at typed post ⊢
  cases typed with
  | gap bad => contradiction
  | @number _ n bound =>
    have framed := (promises_iff decl clauses _ xs limit n).mp post
    rw [exactResult small bound framed]
    rfl

#print axioms total

/-- Discharge the interpretation internally. The caller need only supply
    the original bytes and typed arguments. The input slice is preserved. -/
theorem executes {bs : List UInt8} (ok : verified bs = true) :
    ∃ p f code, (∀ q, Represents bs q ↔ q = p) ∧ p.fns[20]? = some f ∧
      f.body = some code ∧
      ∀ (xs : List Int) (limit : Nat), EchoParse.Bytes xs → xs.length < 2^64 →
        limit < 2^64 → ∀ input,
        ∃ depth steps, ∀ b : Budget, depth ≤ b.depth → steps ≤ b.steps →
          ∀ fuel, rank b (⟨Raw.start machine 20 code,[],0⟩ : Config Window) < fuel →
            ∃ out, Calls.enter p 20 (args xs limit) b fuel input = .success out ∧
              out.value = number (expected xs limit) .Usize ∧
              out.memory.live.store.locals[0]? = some (EchoParse.input xs) ∧
              Calls.Ensures p 20 (args xs limit) b fuel out input := by
  obtain ⟨p,f,code,repr,slot,body,⟨m,follows⟩,runs⟩ := total ok
  obtain ⟨q,read,tests⟩ := (Option.any_eq_true ..).mp ok
  have decoded : decodeAll bs = some q := by
    simpa only [EchoModel.decode,decodeAll,decodeAt,packQuickEq] using read
  have eq := (repr q).mp (represents decoded)
  subst q
  rw [slot,Option.any_some] at tests
  have decl := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp tests).1).1
  have view : 0 ∈ Calls.viewsOf f := by
    simp [Calls.viewsOf,Calls.params,(signature decl).1]
  refine ⟨p,f,code,repr,slot,body,?_⟩
  intro xs limit bytes size small input
  obtain ⟨depth,steps,go⟩ := @runs m follows xs limit bytes size small input
  refine ⟨depth,steps,fun b deep long fuel enough => ?_⟩
  obtain ⟨out,done,val,_,ensured⟩ := go b deep long fuel enough
  refine ⟨out,done,val,?_,ensured⟩
  obtain ⟨g,_,_,_,start,_,last,_,_,_,_,kept,_⟩ := ensured
  obtain ⟨_,same,_⟩ := start
  rw [slot] at same
  cases same
  rw [last]
  exact kept 0 view

#print axioms executes
end Makoto.S1.Raw.Full.Goal.EchoFrameInput
