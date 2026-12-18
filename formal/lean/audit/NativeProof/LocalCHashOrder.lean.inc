import LocalCHashReads

/-!
Evaluate the read and lookup_read in every legal order. Dependency
edges require the actual pointer and both index values before the call.
The surrounding slot read may come before, after, or among its arguments.
-/
namespace NativeProof.LocalCHash
open LocalCFrame (Memory Visible Byte Action Effect permit)
open LocalCEvaluation (Eval Inserts Policy Files Event Ready necessary)
open LocalCTest (word little)
open LocalCImages (Code Certified observe)
open LocalCGuardLog (Lookup marked send)
open LocalCTransferLog (Clock)
open LocalCLookupIO (site issue siteSafe issueSafe siteInserts issueInserts seqSafe seqInserts
  prefixEval prefixInserts)
open LocalCPrint (Allowed)
open LocalStdioForward (Piece)
open LocalCInterleave (legal ordered Values put)

variable {v : Visible} {p : Policy} {m u t : Memory} {f g : Files}
  {es : List Event} {a n x : Nat} {op : Action} {e : Effect}
  {s : Slots} {data i h : Nat} {b : Byte} {bs : List Byte} {c : Clock} {live : Bool}
  {raw obs : Code} {k l : Nat → Code}

def values (mode : Bool) (data i h : Nat) (b : Byte) : Values Occ
  | .ptr => data
  | .ix => i
  | .arg => if mode then i else 0
  | .slot => h
  | .byte => b.val

def event (s : Slots) (m : Memory) (data i : Nat) (j : Occ) : List Event :=
  if j = .arg then []
  else [readEvent m (address s (values false data i 0 0) j) (width j)]

def events (s : Slots) (m : Memory) (data i : Nat) (xs : List Occ) :=
  xs.flatMap (event s m data i)

def sent (mode : Bool) (p : Policy) (f : Files) (c : Clock) (data i : Nat)
    (b : Byte) (js : List Occ) :=
  if .byte ∈ js ∧ mode = true then emitted p f c i (data+i) b.val else f

variable {mode : Bool} {r : Values Occ} {j : Occ} {xs : List Occ}

theorem count (s : Slots) (m : Memory) (data i : Nat) (sched : legal labels needs xs = true) :
    (events s m data i xs).length = 4 := by
  have aux : ∀ {ys zs}, List.Perm ys zs →
      (events s m data i ys).length = (events s m data i zs).length := by
    intro ys zs order
    unfold events
    induction order with
    | nil => rfl
    | cons _ _ ih => simp [ih]
    | swap => simp; omega
    | trans _ _ l r => exact l.trans r
  rw [aux (List.isPerm_iff.mp (Bool.and_eq_true_iff.mp sched).1)]
  rfl

theorem fetchEval (st : State v m s data i h (b::bs)) (ok : Lookup c live)
    (known : ∀ z ∈ needs j, r z = values mode data i h b z)
    (next : Eval p (k (values mode data i h b j)) m (sent mode p f c data i b [j]) () u g es) :
    Eval p (fetch v c live mode s r j k) m f () u g (event s m data i j ++ es) := by
  cases j with
  | slot => exact loadEval st.slot next
  | ptr => exact loadEval (st.source.dataPtr (by simp)) next
  | ix => exact loadEval st.index next
  | arg =>
    cases mode
    · exact next
    · exact sampleEval st.index next
  | byte =>
    have ptr : r .ptr = data := known .ptr (by simp [needs])
    have ix : r .ix = i := known .ix (by simp [needs])
    simp only [fetch, address, width, ptr, ix, reduceCtorEq, if_false, true_and]
    apply loadEval st.source.head
    cases mode
    · exact next
    · have arg : r .arg = i := known .arg (by simp [needs])
      have lim := st.layout.small
      have ptrLim := st.layout.endByte
      simp only [List.length_cons] at lim ptrLim
      rw [arg]
      exact prefixEval (reportSafe v p m f ok (i := i) (a := data+i) (by omega) (by omega) b) next

theorem bodyEval (st : State v m s data i h (b::bs)) (ok : Lookup c live)
    (sched : legal labels needs xs = true)
    (next : Eval p (k (step h b)) m
      (if mode then emitted p f c i (data+i) b.val else f) () u g es) :
    Eval p (body v c live mode s xs k) m f () u g (events s m data i xs ++ es) := by
  let good := values mode data i h b
  have aux : ∀ js prev r f, ordered needs prev js = true → js.Nodup →
      (∀ j, j ∈ prev ∨ j ∈ js) → (∀ j ∈ prev, r j = good j) →
      Eval p (k (step h b)) m (sent mode p f c data i b js) () u g es →
      Eval p (reads v c live mode s k js r) m f () u g (events s m data i js ++ es) := by
    intro js
    induction js with
    | nil =>
      intro prev r f _ _ complete known go
      have eq : r = good := funext fun j => known j ((complete j).resolve_right List.not_mem_nil)
      rw [reads, eq]
      exact go
    | cons j js ih =>
      intro prev r f valid nodup complete known go
      obtain ⟨ready, tail⟩ := Bool.and_eq_true_iff.mp valid
      obtain ⟨fresh, rest⟩ := List.nodup_cons.mp nodup
      have before : ∀ z ∈ needs j, r z = good z := fun z hz => known z
        (List.contains_iff_mem.mp (List.all_eq_true.mp ready z hz))
      rw [reads, events, List.flatMap_cons, List.append_assoc]
      apply fetchEval st ok before
      apply ih _ _ _ tail rest
      · intro z
        rcases complete z with old | future
        · exact .inl (List.mem_cons_of_mem _ old)
        rcases List.mem_cons.mp future with rfl | later
        · exact .inl List.mem_cons_self
        · exact .inr later
      · intro z hz
        by_cases eq : z = j
        · simp [put,eq,good]
        rw [put, if_neg eq]
        exact known z ((List.mem_cons.mp hz).resolve_left eq)
      · by_cases byte : .byte = j
        · subst j
          simpa [sent, fresh] using go
        · simpa [sent, byte] using go
  obtain ⟨perm, valid⟩ := Bool.and_eq_true_iff.mp sched
  have order := List.isPerm_iff.mp perm
  have all : ∀ j, j ∈ xs := fun j => order.mem_iff.mpr (by cases j <;> simp [labels])
  apply aux xs [] (fun _ => 0) f valid (order.nodup_iff.mpr (by decide))
    (fun j => .inr (all j)) (by simp)
  simpa only [sent, all .byte, true_and] using next

theorem controls :
    legal labels needs [.ptr,.ix,.slot,.arg,.byte] = true ∧
    legal labels needs [.arg,.ix,.ptr,.byte,.slot] = true ∧
    legal labels needs [.slot,.arg,.ix,.byte,.ptr] = false ∧
    legal labels needs [.slot,.ptr,.ix,.arg,.byte,.byte] = false ∧
    legal labels needs [.slot,.ptr,.arg,.byte] = false := by decide

run_cmd do
  checkNativeProofAxioms ``count
  checkNativeProofAxioms ``fetchEval
  checkNativeProofAxioms ``bodyEval
  checkNativeProofAxioms ``controls

end NativeProof.LocalCHash
