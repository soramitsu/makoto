import DataCallGenericBytes
import DataCallGenericSwap

/-! Exactly four steps suffice. An intrinsic dispatch needs no extra
    frame. The proof covers the complete original argument array. -/
namespace Makoto.S1.Raw.Full.Calls.Separation.Generic
open Schema Goal
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536

variable {b : Budget} {k n : Nat} {xs : List UInt8} {i j : Nat} {s t : State}

theorem stepHere (room : k < b.steps) (pc : k < 4) :
    spent machine b (cfg k) = false ∧
    step machine program b {} (cfg k) =
      if k < 3 then ⟨.next,.running,cfg (k+1)⟩ else ⟨.ret,.returned,cfg (k+1)⟩ := by
  have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  have openStep : ¬ b.steps ≤ k := by omega
  have openNext : ¬ b.steps < k+1 := by omega
  rcases cases with rfl|rfl|rfl|rfl <;>
    simp [step,spent,cfg,dispatch,machine,Raw.advance,code,fetch,locking,plan,atom,invoke,program,
      Exchange.swap,act,openStep,openNext] <;> omega

theorem turn (room : k < b.steps) (pc : k < 3)
    (effect : effectAt machine engine program caller s (cfg k).live.stack = .ok {data := t})
    (okay : engine.shape program caller t = true) :
    drive machine engine program caller b (n+1) (cfg k) s =
      (drive machine engine program caller b n (cfg (k+1)) t).before {data := t} := by
  obtain ⟨no,next⟩ := stepHere room (by omega)
  rw [if_pos pc] at next
  simp only [drive,no,Bool.false_eq_true,if_false,effect,okay,if_true,next]

theorem shaped (b : Budget) (m : Store) (shape : typed program caller m = true) :
    engine.shape program caller (run b m) = true :=
  (bootShape (p := program) (f := caller) (fid := 1) (b := b) (g := caller) (input := noInput) rfl).trans shape

theorem finishAt (room : 3 < b.steps) (h : Input xs i j) :
    let t := run b (callStore xs i j)
    drive machine engine program caller b (n+1) (cfg 3) t =
      .success ⟨cfg 4,t,unit,[{}],[t]⟩ := by
  obtain ⟨no,next⟩ := stepHere room (by omega)
  rw [if_neg (by decide)] at next
  have okay : engine.shape program caller (run b (callStore xs i j)) = true :=
    shaped _ _ (shapedCall h)
  simp only [drive,no,Bool.false_eq_true,if_false,last,okay,if_true,next,canFinish h]

def answerAt (h : Input xs i j) (b : Budget) : Good :=
  let t := run b (callStore (swapped h) i j)
  ⟨cfg 4,t,unit,[{},{},{},{}],[run b (firstStore xs i j),run b (callStore xs i j),t,t]⟩

theorem completed (h : Input xs i j) (depth : 0 < b.depth) (room : 4 ≤ b.steps) (n : Nat) :
    entryAt 256 wire 1 (values xs i j) b (n+4) = .success (answerAt h b) := by
  have firstOK : engine.shape program caller (run b (firstStore xs i j)) = true :=
    shaped _ _ (shapedFirst h)
  have secondOK : engine.shape program caller (run b (callStore xs i j)) = true :=
    shaped _ _ (shapedCall h)
  have thirdOK : engine.shape program caller (run b (callStore (swapped h) i j)) = true :=
    shaped _ _ (shapedCall (swappedInput h))
  rw [entryRead decoded,starts (begins h depth)]
  change drive machine engine program caller b (n+3+1) (cfg 0) (run b (startStore xs i j)) = _
  rw [turn (b := b) (k := 0) (n := n+2+1) (by omega) (by decide) (first h b) firstOK,
    turn (b := b) (k := 1) (n := n+1+1) (by omega) (by decide) (second h b) secondOK,
    turn (b := b) (k := 2) (n := n+1) (by omega) (by decide) (third h b) thirdOK,
    finishAt (b := b) (by omega) (swappedInput h)]
  rfl

theorem total (h : Input xs i j) (depth : 0 < b.depth) (room : 4 ≤ b.steps) (fuel : 4 ≤ n) :
    ∃ out ys, entryAt 256 wire 1 (values xs i j) b n = .success out ∧
      Ensures program 1 (values xs i j) b n out ∧ Lengths program caller (values xs i j) out ∧
      out.state.ticks = 4 ∧ out.value = unit ∧ out.memory.live.store.locals[0]? = some (array ys) ∧
      ys.length = xs.length ∧ ys[i]? = xs[j]? ∧ ys[j]? = xs[i]? ∧
      ∀ k, k ≠ i → k ≠ j → ys[k]? = xs[k]? := by
  have ran := completed h depth room (n-4)
  rw [Nat.sub_add_cancel fuel] at ran
  rcases (certified h b n).2 with ⟨out,success,post,len⟩ | ⟨_,_,_,bad,_⟩
  · rw [ran] at success
    cases success
    exact ⟨_,swapped h,ran,post,len,rfl,rfl,rfl,by simp [swapped],positions h⟩
  · rw [ran] at bad; cases bad

def Cut (r : Result) : Prop := ∃ site ticks, r = .rejected .limit site ticks

theorem short (pc : k < 4) (stop : n = 0 ∨ b.steps ≤ k) :
    Cut (drive machine engine program caller b n (cfg k) s) := by
  cases n with
  | zero => exact ⟨_,_,rfl⟩
  | succ n =>
    have full : b.steps ≤ k := by omega
    have no : spent machine b (cfg k) = true := by
      have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases cases with rfl|rfl|rfl|rfl <;>
        simp [spent,cfg,machine,Raw.advance,code,full]
    rw [drive,if_pos no]
    exact ⟨_,_,rfl⟩

theorem earlier (pc : k < 3)
    (effect : effectAt machine engine program caller s (cfg k).live.stack = .ok {data := t})
    (okay : engine.shape program caller t = true)
    (later : ∀ m, n = m+1 → k < b.steps → Cut (drive machine engine program caller b m (cfg (k+1)) t)) :
    Cut (drive machine engine program caller b n (cfg k) s) := by
  by_cases stop : n = 0 ∨ b.steps ≤ k
  · exact short (by omega) stop
  cases n with
  | zero => exact False.elim (stop (.inl rfl))
  | succ m =>
    have room : k < b.steps := by omega
    obtain ⟨site,ticks,cut⟩ := later m rfl room
    rw [turn room pc effect okay,cut]
    exact ⟨site,ticks,rfl⟩

theorem cutoff (h : Input xs i j) (missing : b.depth = 0 ∨ b.steps < 4 ∨ n < 4) :
    Cut (entryAt 256 wire 1 (values xs i j) b n) := by
  rw [entryRead decoded]
  by_cases depth : b.depth = 0
  · unfold enter
    rw [if_pos depth]
    exact ⟨0,0,rfl⟩
  rw [starts (begins h (by omega))]
  refine earlier (by decide) (first h b) (shaped _ _ (shapedFirst h)) ?_
  intro a e _
  refine earlier (by decide) (second h b) (shaped _ _ (shapedCall h)) ?_
  intro c f _
  refine earlier (by decide) (third h b) (shaped _ _ (shapedCall (swappedInput h))) ?_
  intro d g _
  exact short (by decide) (by omega)

#print axioms completed
#print axioms total
#print axioms cutoff
end Makoto.S1.Raw.Full.Calls.Separation.Generic
