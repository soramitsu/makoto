
private def body : Program
$operations$  | _ => .next
private def candidate (pc : Nat) : Op := if pc < 3 ∨ (0xdc/4 ≤ pc ∧ pc < $size$) then body pc else .bad
private def raw : Array Nat := #[$words$]
private def imageCode (pc : Nat) : Op := if pc < 3 ∨ (0xdc/4 ≤ pc ∧ pc < raw.size) then decode pc raw[pc]! else .bad
private theorem lifted : imageCode = candidate := by
  have inside : ∀ i : Fin $size$, imageCode i = candidate i := by decide +kernel
  funext pc; by_cases h : pc < $size$
  · exact inside ⟨pc,h⟩
  · simp only [imageCode]; have big : ¬pc < raw.size := by change ¬pc < $size$; exact h
    have atLeast : ¬pc < 3 := by omega
    simp [big, atLeast, candidate, h]
private theorem entry (len n a b : Nat) (g0 : n ≤ len) :
    walk candidate len 3 (.live 0 n a b) = .live 55 (n) (n) (len) := by
  simp [walk,step,candidate, body, *] <;> (first | rfl | omega)
private theorem large (len n a b : Nat) (g0 : ¬ n < 64) :
    walk candidate len 2 (.live 55 n a b) = .live 57 (n) (n) (64) := by
  simp [walk,step,candidate, body, *] <;> (first | rfl | omega)
private theorem small (len n a b : Nat) (g0 : n < 64) :
    walk candidate len 2 (.live 55 n a b) = .live 175 (n) (n) (64) := by
  simp [walk,step,candidate, body, *] <;> (first | rfl | omega)
private theorem seed (len n a b : Nat) (g0 : 16 ≤ n) :
    walk candidate len 11 (.live 57 n a b) = .live 68 (n-16) (a) (b) := by
  simp [walk,step,candidate, body, *] <;> (first | rfl | omega)
private theorem foldMore (len n a b : Nat) (g0 : 16 ≤ n) (g1 : 15 < n-16) :
    walk candidate len 10 (.live 68 n a b) = .live 68 (n-16) (n-16) (15) := by
  simp [walk,step,candidate, body, *] <;> (first | rfl | omega)
private theorem foldLast (len n a b : Nat) (g0 : 16 ≤ n) (g1 : ¬ 15 < n-16) :
    walk candidate len 10 (.live 68 n a b) = .live 78 (n-16) (n-16) (15) := by
  simp [walk,step,candidate, body, *] <;> (first | rfl | omega)
private theorem longFourMore (len n a b : Nat) (g0 : 4 ≤ n) (g1 : 3 < n-4) :
    walk candidate len 22 (.live 144 n a b) = .live 144 (n-4) (n-4) (3) := by
  simp [walk,step,candidate, body, *] <;> (first | rfl | omega)
private theorem longFourLast (len n a b : Nat) (g0 : 4 ≤ n) (g1 : ¬ 3 < n-4) :
    walk candidate len 22 (.live 144 n a b) = .live 166 (n-4) (n-4) (3) := by
  simp [walk,step,candidate, body, *] <;> (first | rfl | omega)
private theorem shortFourMore (len n a b : Nat) (g0 : 4 ≤ n) (g1 : 3 < n-4) :
    walk candidate len 22 (.live 180 n a b) = .live 180 (n-4) (n-4) (3) := by
  simp [walk,step,candidate, body, *] <;> (first | rfl | omega)
private theorem shortFourLast (len n a b : Nat) (g0 : 4 ≤ n) (g1 : ¬ 3 < n-4) :
    walk candidate len 22 (.live 180 n a b) = .live 202 (n-4) (n-4) (3) := by
  simp [walk,step,candidate, body, *] <;> (first | rfl | omega)
private theorem reducedFour (len n a b : Nat) (g0 : ¬ n < 4) :
    walk candidate len 66 (.live 78 n a b) = .live 144 (n) (n) (4) := by
  simp [walk,step,candidate, body, *] <;> (first | rfl | omega)
private theorem reducedTail (len n a b : Nat) (g0 : n < 4) :
    walk candidate len 66 (.live 78 n a b) = .live 166 (n) (n) (4) := by
  simp [walk,step,candidate, body, *] <;> (first | rfl | omega)
private theorem scalarFour (len n a b : Nat) (g0 : ¬ n < 4) :
    walk candidate len 3 (.live 175 n a b) = .live 178 (n) (n) (4) := by
  simp [walk,step,candidate, body, *] <;> (first | rfl | omega)
private theorem scalarTail (len n a b : Nat) (g0 : n < 4) :
    walk candidate len 3 (.live 175 n a b) = .live 202 (n) (n) (4) := by
  simp [walk,step,candidate, body, *] <;> (first | rfl | omega)
private theorem shortSetup (len n a b : Nat)  :
    walk candidate len 2 (.live 178 n a b) = .live 180 (n) (a) (b) := by
  simp [walk,step,candidate, body, *] <;> (first | rfl | omega)
private theorem longEmpty (len n a b : Nat) (g0 : n = 0) :
    walk candidate len 1 (.live 166 n a b) = .live 212 (n) (a) (b) := by
  simp [walk,step,candidate, body, *] <;> (first | rfl | omega)
private theorem longBytes (len n a b : Nat) (g0 : n ≠ 0) :
    walk candidate len 1 (.live 166 n a b) = .live 167 (n) (a) (b) := by
  simp [walk,step,candidate, body, *] <;> (first | rfl | omega)
private theorem shortEmpty (len n a b : Nat) (g0 : n = 0) :
    walk candidate len 1 (.live 202 n a b) = .live 212 (n) (a) (b) := by
  simp [walk,step,candidate, body, *] <;> (first | rfl | omega)
private theorem shortBytes (len n a b : Nat) (g0 : n ≠ 0) :
    walk candidate len 1 (.live 202 n a b) = .live 203 (n) (a) (b) := by
  simp [walk,step,candidate, body, *] <;> (first | rfl | omega)
private theorem shortByteSetup (len n a b : Nat)  :
    walk candidate len 2 (.live 203 n a b) = .live 205 (n) (a) (b) := by
  simp [walk,step,candidate, body, *] <;> (first | rfl | omega)
private theorem longByteMore (len n a b : Nat) (g0 : 1 ≤ n) (g1 : n ≠ 1) :
    walk candidate len 7 (.live 167 n a b) = .live 167 (n-1) (n) (1) := by
  simp [walk,step,candidate, body, *] <;> (first | rfl | omega)
private theorem longByteLast (len n a b : Nat) (g0 : 1 ≤ n) (g1 : n = 1) :
    walk candidate len 7 (.live 167 n a b) = .live 174 (n-1) (n) (1) := by
  simp [walk,step,candidate, body, *] <;> (first | rfl | omega)
private theorem shortByteMore (len n a b : Nat) (g0 : 1 ≤ n) (g1 : n ≠ 1) :
    walk candidate len 7 (.live 205 n a b) = .live 205 (n-1) (n) (1) := by
  simp [walk,step,candidate, body, *] <;> (first | rfl | omega)
private theorem shortByteLast (len n a b : Nat) (g0 : 1 ≤ n) (g1 : n = 1) :
    walk candidate len 7 (.live 205 n a b) = .live 212 (n-1) (n) (1) := by
  simp [walk,step,candidate, body, *] <;> (first | rfl | omega)
private theorem longJump (len n a b : Nat)  :
    walk candidate len 1 (.live 174 n a b) = .live 212 (n) (a) (b) := by
  simp [walk,step,candidate, body, *] <;> (first | rfl | omega)
private theorem finish (len n a b : Nat)  :
    walk candidate len 2 (.live 212 n a b) = .returned := by
  simp [walk,step,candidate, body, *] <;> (first | rfl | omega)
private theorem returnNative (len n a b : Nat)  : Returns candidate len (.live 212 (n) (a) (b)) := by
  exact ⟨2,finish ..⟩
private theorem returnJump (len n a b : Nat)  : Returns candidate len (.live 174 (n) (a) (b)) := by
  exact before _ _ _ _ _ (longJump ..) (returnNative ..)
private theorem longBytesReturn (len n a b : Nat) (ready : 1 ≤ n) : Returns candidate len (.live 167 (n) (a) (b)) := by
  by_cases again : n ≠ 1
  · exact before _ _ _ _ _ (longByteMore len n a b ready again) (longBytesReturn len (n-1) _ _ (by omega))
  · exact before _ _ _ _ _ (longByteLast len n a b ready (by omega)) (returnJump ..)
termination_by n
decreasing_by omega
private theorem shortBytesReturn (len n a b : Nat) (ready : 1 ≤ n) : Returns candidate len (.live 205 (n) (a) (b)) := by
  by_cases again : n ≠ 1
  · exact before _ _ _ _ _ (shortByteMore len n a b ready again) (shortBytesReturn len (n-1) _ _ (by omega))
  · exact before _ _ _ _ _ (shortByteLast len n a b ready (by omega)) (returnNative ..)
termination_by n
decreasing_by omega
private theorem shortBytesSetupReturn (len n a b : Nat) (ready : 1 ≤ n) : Returns candidate len (.live 203 (n) (a) (b)) := by
  exact before _ _ _ _ _ (shortByteSetup ..) (shortBytesReturn _ _ _ _ ready)
private theorem longTailReturn (len n a b : Nat)  : Returns candidate len (.live 166 (n) (a) (b)) := by
  by_cases empty : n = 0
  · exact before _ _ _ _ _ (longEmpty _ _ _ _ empty) (returnNative ..)
  · exact before _ _ _ _ _ (longBytes _ _ _ _ empty) (longBytesReturn _ _ _ _ (by omega))
private theorem shortTailReturn (len n a b : Nat)  : Returns candidate len (.live 202 (n) (a) (b)) := by
  by_cases empty : n = 0
  · exact before _ _ _ _ _ (shortEmpty _ _ _ _ empty) (returnNative ..)
  · exact before _ _ _ _ _ (shortBytes _ _ _ _ empty) (shortBytesSetupReturn _ _ _ _ (by omega))
private theorem longFourReturn (len n a b : Nat) (ready : 4 ≤ n) : Returns candidate len (.live 144 (n) (a) (b)) := by
  by_cases again : 3 < n-4
  · exact before _ _ _ _ _ (longFourMore len n a b ready again) (longFourReturn len (n-4) _ _ (by omega))
  · exact before _ _ _ _ _ (longFourLast len n a b ready (by omega)) (longTailReturn ..)
termination_by n
decreasing_by omega
private theorem shortFourReturn (len n a b : Nat) (ready : 4 ≤ n) : Returns candidate len (.live 180 (n) (a) (b)) := by
  by_cases again : 3 < n-4
  · exact before _ _ _ _ _ (shortFourMore len n a b ready again) (shortFourReturn len (n-4) _ _ (by omega))
  · exact before _ _ _ _ _ (shortFourLast len n a b ready (by omega)) (shortTailReturn ..)
termination_by n
decreasing_by omega
private theorem shortSetupReturn (len n a b : Nat) (ready : 4 ≤ n) : Returns candidate len (.live 178 (n) (a) (b)) := by
  exact before _ _ _ _ _ (shortSetup ..) (shortFourReturn _ _ _ _ ready)
private theorem reducedReturn (len n a b : Nat)  : Returns candidate len (.live 78 (n) (a) (b)) := by
  by_cases low : n < 4
  · exact before _ _ _ _ _ (reducedTail _ _ _ _ low) (longTailReturn ..)
  · exact before _ _ _ _ _ (reducedFour _ _ _ _ low) (longFourReturn _ _ _ _ (by omega))
private theorem scalarReturn (len n a b : Nat)  : Returns candidate len (.live 175 (n) (a) (b)) := by
  by_cases low : n < 4
  · exact before _ _ _ _ _ (scalarTail _ _ _ _ low) (shortTailReturn ..)
  · exact before _ _ _ _ _ (scalarFour _ _ _ _ low) (shortSetupReturn _ _ _ _ (by omega))
private theorem foldReturn (len n a b : Nat) (ready : 16 ≤ n) : Returns candidate len (.live 68 (n) (a) (b)) := by
  by_cases again : 15 < n-16
  · exact before _ _ _ _ _ (foldMore len n a b ready again) (foldReturn len (n-16) _ _ (by omega))
  · exact before _ _ _ _ _ (foldLast len n a b ready (by omega)) (reducedReturn ..)
termination_by n
decreasing_by omega
private theorem seedReturn (len n a b : Nat) (ready : 64 ≤ n) : Returns candidate len (.live 57 (n) (a) (b)) := by
  exact before _ _ _ _ _ (seed _ _ _ _ (by omega)) (foldReturn _ _ _ _ (by omega))
private theorem sizeReturn (len n a b : Nat)  : Returns candidate len (.live 55 (n) (a) (b)) := by
  by_cases low : n < 64
  · exact before _ _ _ _ _ (small _ _ _ _ low) (scalarReturn ..)
  · exact before _ _ _ _ _ (large _ _ _ _ low) (seedReturn _ _ _ _ (by omega))
theorem prefixReturns (len n a b : Nat) (valid : n ≤ len) (_word : len < 2^64) :
    Returns imageCode len (.live 0 n a b) := by
  rw [lifted]; exact before _ _ _ _ _ (entry _ _ _ _ valid) (sizeReturn ..)
private def changedWords := raw.set! 77 $altered$
private def changed (pc : Nat) : Op := if pc < 3 ∨ (0xdc/4 ≤ pc ∧ pc < changedWords.size)
  then decode pc changedWords[pc]! else .bad
private def stuck := State.live 77 32 32 15
private theorem changedReaches : walk changed 64 25 (.live 0 64 0 0) = stuck := by decide +kernel
private theorem changedSpins : step changed 64 stuck = stuck := by decide +kernel
private theorem forever (k : Nat) : walk changed 64 k stuck = stuck := by
  induction k with | zero => rfl | succ _ h => simpa [walk,changedSpins] using h
theorem backedgeRejected : ¬ Returns changed 64 (.live 0 64 0 0) := by
  rintro ⟨k,h⟩
  have v : walk changed 64 (25+k) (.live 0 64 0 0) = stuck := by rw [walk_add,changedReaches,forever]
  rw [Nat.add_comm 25 k,walk_add,h] at v
  have stopped : walk changed 64 25 .returned = .returned := rfl
  rw [stopped] at v; contradiction
private def wrapperWords : Array Nat := #[$wrapper$]
inductive CallerState where | start | loaded (n : Nat) | callee (s : State) | invalid deriving DecidableEq
private def callerStep (len a b : Nat) : CallerState → CallerState
  | .start => if wrapperWords[0]! = 0xf9400401 then .loaded len else .invalid
  | .loaded n => if wrapperWords[1]!/2^26 = 5 ∧ branchTarget $caller$ 26
      (wrapperWords[1]!%2^26) = some $entry$ then .callee (.live 0 n a b) else .invalid
  | .callee s => .callee (step imageCode len s)
  | .invalid => .invalid
private def callerWalk (len a b : Nat) : Nat → CallerState → CallerState
  | 0,s => s | k+1,s => callerWalk len a b k (callerStep len a b s)
private theorem entered (len a b : Nat) : callerStep len a b (callerStep len a b .start) = .callee (.live 0 len a b) := by rfl
private theorem throughCall (len a b k : Nat) (s : State) :
    callerWalk len a b k (.callee s) = .callee (walk imageCode len k s) := by
  induction k generalizing s with | zero => rfl | succ k ih => exact ih _
theorem checksumReturns (len a b : Nat) (valid : len < 2^64) :
    ∃ k, callerWalk len a b k .start = .callee .returned := by
  obtain ⟨k,h⟩ := prefixReturns len len a b (by omega) valid
  refine ⟨k+2,?_⟩; change callerWalk len a b k (callerStep len a b (callerStep len a b .start)) = _
  rw [entered,throughCall,h]
theorem emptyPrefix : walk imageCode 0 11 (.live 0 0 0 0) = .returned := by decide +kernel
theorem emptyChecksum : callerWalk 0 0 0 13 .start = .callee .returned := by decide +kernel
end Norito.Release.Crc16
