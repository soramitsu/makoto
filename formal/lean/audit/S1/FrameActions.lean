import FrameContinuation

/-! Instructions of the flat continuation driver reconstruct the
    corresponding action of the proof-producing evaluator. -/
namespace NativeProof.Frames
open CoreExec RuntimeControl RuntimeTrace RuntimeFrame RuntimeMachine TypeErasure
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {p : Program} {depth g : Nat} {k : Next} {r : Return} {s t : Slots}
    {a : TStmt} {yes no h body : List TStmt} {o : TOp} {v : Value} {b : Bool}

theorem returned {α : Type} {x : Option α} {v : α} (h : x = some v) :
    RuntimeEval.returned x = some ⟨v,h⟩ := by
  subst x
  rfl

theorem update (step : Local a s t) (after : k t g) : acts p depth a k r s g := by
  intro height enough
  cases height with
  | zero => omega
  | succ n =>
    cases step with
    | @letv _ _ val _ _ value dest =>
      refine ⟨.normal _ _ (.letv val.property dest), ?_, Nat.le_refl _, after⟩
      simp [action,value,returned dest]
    | assign obs to =>
      refine ⟨.normal _ _ (.assign obs to), ?_, Nat.le_refl _, after⟩
      simp [action,returned obs,returned to]
    | bounds obs base to =>
      refine ⟨.normal _ _ (.bounds obs base to), ?_, Nat.le_refl _, after⟩
      simp only [action]
      split
      · rename_i _ _ _ observed found
        rw [obs] at observed
        rw [base] at found
        cases observed
        cases found
        simp [returned to]
      · simp_all

theorem ret (observed : o.typed (read s) = some v) (done : r v s g) :
    acts p depth (.ret o) k r s g := by
  intro height enough
  cases height with
  | zero => omega
  | succ n =>
    refine ⟨.returned _ _ _ (.ret observed), ?_, Nat.le_refl _, done⟩
    simp [action,returned observed]

/-- This is definitionally equal to the evaluator's internal Boolean read. -/
private def test (s : Slots) (o : TOp) : Option { b : Bool // o.typed (read s) = some (.flag b) } :=
  match o.typed (read s) with
  | some (.flag b) => some ⟨b,rfl⟩
  | _ => none

private theorem testOk (ok : o.typed (read s) = some (.flag b)) : test s o = some ⟨b,ok⟩ := by
  unfold test
  generalize o.typed (read s) = z at ok ⊢
  subst z
  rfl

private theorem chosen (n : Nat) (depth g : Nat) (s : Slots) (o : TOp) (yes no : List TStmt) :
    action p (n+1) depth g (.branch o yes no) s = (do
      let ⟨b,hb⟩ ← test s o
      match ← block p n depth g (if b then yes else no) s with
      | .normal t g' ran => return .normal t g' (.branch hb ran)
      | .returned v t g' ran => return .returned v t g' (.branch hb ran)) := by
  rw [action]
  congr 1
  funext arg
  cases arg
  dsimp only
  congr 1
  funext receipt
  cases receipt <;> rfl

theorem branch (observed : o.typed (read s) = some (.flag b))
    (after : blocks p depth (if b then yes else no) k r s g) :
    acts p depth (.branch o yes no) k r s g := by
  intro height enough
  cases height with
  | zero => omega
  | succ n =>
    obtain ⟨receipt,ran,post⟩ := after n (by omega)
    cases receipt with
    | normal t m proof =>
      refine ⟨.normal t m (.branch observed proof), ?_, post⟩
      simp [chosen,testOk observed,ran]
    | returned v t m proof =>
      refine ⟨.returned v t m (.branch observed proof), ?_, post⟩
      simp [chosen,testOk observed,ran]

theorem enterLoop (after : loops p depth h o body k r s g) :
    acts p depth (.loop h o body) k r s g := by
  intro height enough
  cases height with
  | zero => omega
  | succ n =>
    obtain ⟨receipt,ran,post⟩ := after n (by omega)
    cases receipt with
    | normal t m proof =>
      refine ⟨.normal t m (.loop proof), ?_, post⟩
      simp [action,ran]
    | returned v t m proof =>
      refine ⟨.returned v t m (.loop proof), ?_, post⟩
      simp [action,ran]

theorem call {id d inner : Nat} {f : TypedFn} {args : List TArg} {params : List Value}
    (target : p id = some f) (bound : bindArgs s args = some params)
    (fits : params.length ≤ f.locals.length) (room : enter depth = some inner)
    (after : blocks p inner f.body (fun _ _ => False)
      (fun v finals m => ∃ post next, restore finals 0 (suspended s args) args = some post ∧
        put post d v = some next ∧ k next m)
      (setup f.locals.length params) g) :
    acts p depth (.call d id args) k r s g := by
  intro height enough
  cases height with
  | zero => omega
  | succ n =>
    obtain ⟨receipt,ran,post⟩ := after n (by omega)
    cases receipt with
    | normal t m proof => exact post.2.elim
    | returned v t m proof =>
      obtain ⟨gas,post,next,copy,write,done⟩ := post
      rw [writeback] at copy
      have sent := inputs bound
      refine ⟨.normal next m (.call target sent fits proof copy write), ?_, gas, done⟩
      simp [action,returned target,returned sent,room,fits,ran,returned copy,returned write]

end NativeProof.Frames
