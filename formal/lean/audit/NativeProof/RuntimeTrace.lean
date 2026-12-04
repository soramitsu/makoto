import audit.NativeProof.RuntimeControl
import audit.NativeProof.RuntimeRvalue
import audit.NativeProof.MatrixDriver

/-! Finite successful traces of the kernel's production-style typed statements.
Executed Let expressions are reconstructed by the typed rvalue rules.
All control decisions, call frames, reads, writes and successful returns
are derived, including when the callee and caller require different budgets. -/
namespace NativeProof.RuntimeTrace
open RuntimeFrame RuntimeControl TypeErasure CoreExec

abbrev Program := Nat → Option TypedFn
def erased (p : Program) (i : Nat) := (p i).map TypedFn.erase

mutual
  inductive Block (p : Program) : List TStmt → Slots → Exit → Type
    | empty : Block p [] s (.normal s)
    | next (stmt : Action p a s (.normal t)) (tail : Block p rest t out) :
        Block p (a :: rest) s out
    | early (stmt : Action p a s (.returned v t)) : Block p (a :: rest) s (.returned v t)
  inductive Action (p : Program) : TStmt → Slots → Exit → Type
    | letv (value : RuntimeRvalue.Eval s e v) (dest : put s d v = some t) :
        Action p (.letv d e) s (.normal t)
    | assign (observed : o.typed (read s) = some v) (to : writeAt s place v = some t) :
        Action p (.assign place o) s (.normal t)
    | bounds {i : Nat} (observed : o.typed (read s) = some (.number tag i)) (base : atPlace s place = some (.words ns))
        (to : storeBounds s d i ns.length = some t) : Action p (.bounds d o place) s (.normal t)
    | branch (test : o.typed (read s) = some (.flag b))
        (chosen : Block p (if b then yes else no) s out) : Action p (.branch o yes no) s out
    | loop (path : Iter p h o body s out) : Action p (.loop h o body) s out
    | ret (observed : o.typed (read s) = some v) : Action p (.ret o) s (.returned v s)
    | call {id : Nat} (target : p id = some f) (inputs : args.mapM (input s) = some params)
        (fits : params.length ≤ f.locals.length)
        (body : Block p f.body (setup f.locals.length params) (.returned v returned))
        (copy : copyOut returned args.length 0 s args = some post) (write : put post d v = some next) :
        Action p (.call d id args) s (.normal next)
  inductive Iter (p : Program) : List TStmt → TOp → List TStmt → Slots → Exit → Type
    | headReturn (head : Block p h s (.returned v t)) : Iter p h o b s (.returned v t)
    | stop (head : Block p h s (.normal mid)) (test : o.typed (read mid) = some (.flag false)) :
        Iter p h o b s (.normal mid)
    | bodyReturn (head : Block p h s (.normal mid)) (test : o.typed (read mid) = some (.flag true))
        (body : Block p b mid (.returned v t)) : Iter p h o b s (.returned v t)
    | more (head : Block p h s (.normal mid)) (test : o.typed (read mid) = some (.flag true))
        (body : Block p b mid (.normal next)) (again : Iter p h o b next out) : Iter p h o b s out
end

abbrev Result := Val × Frame
def resumed (p : Nat → Option Fn) (tail : List Stmt) (r : Result) : Exit → Prop
  | .normal s => ∃ k, run p k (erase s) tail = some r
  | .returned v s => r = (v.erase, erase s)

def Sim (p : Nat → Option Fn) (code : List Stmt) (s : Slots) (out : Exit) :=
  ∀ tail r, resumed p tail r out → ∃ k, run p k (erase s) (code ++ tail) = some r

theorem exact_sim (h : Continues p code s out n) : Sim p code s out := by
  intro tail r after
  cases out with
  | normal t =>
    obtain ⟨k, got⟩ := after
    exact ⟨k+n, (h k tail).trans got⟩
  | returned v t =>
    subst r
    exact ⟨n, by simpa [finish] using h 0 tail⟩

theorem concat (h : Sim p a s (.normal t)) (k : Sim p b t out) : Sim p (a++b) s out := by
  intro tail r after
  simpa [List.append_assoc] using h (b++tail) r (k tail r after)

theorem cut (h : Sim p a s (.returned v t)) : Sim p (a++b) s (.returned v t) := by
  intro tail r after
  simpa [List.append_assoc] using h (b++tail) r after

private theorem test_at {o : TOp} {truth : Bool} (g : o.typed (read s) = some (.flag truth)) :
    operand (erase s) o.erase = some (.flag truth) := by
  have e := (operand_commutes (read s) (erase s) (slot_relation s) o).symm
  rw [g] at e
  exact e

private theorem choose {o : TOp} {truth : Bool} (yes no : List Stmt) (test : o.typed (read s) = some (.flag truth))
    (chosen : Sim p (if truth then yes else no) s out) :
    Sim p [.branch o.erase yes no] s out := by
  intro tail r after
  obtain ⟨k, ex⟩ := chosen tail r after
  refine ⟨k+1, ?_⟩
  simp only [List.singleton_append, run, test_at test]
  cases truth <;> exact ex

private theorem unroll (tr : Sim p (h ++ [.branch o (b ++ [.loop h o b]) []]) s out) :
    Sim p [.loop h o b] s out := by
  intro tail r after
  obtain ⟨k, ex⟩ := tr tail r after
  exact ⟨k+1, by simpa [run, List.append_assoc] using ex⟩

private theorem invoke {id : Nat} {p : Program} {f : TypedFn} {args : List TArg} (target : p id = some f) (inputs : args.mapM (input s) = some params)
    (fits : params.length ≤ f.locals.length)
    (callee : Sim (erased p) (eraseBlock f.body) (setup f.locals.length params) (.returned v returned))
    (copy : copyOut returned args.length 0 s args = some post) (dest : put post d v = some next) :
    Sim (erased p) [.call d id (args.map TArg.erase)] s (.normal next) := by
  intro tail r after
  obtain ⟨kt, t⟩ := after
  obtain ⟨kc, c⟩ := callee [] (v.erase, erase returned) rfl
  rw [List.append_nil] at c
  have both := extend_run (erased p) kc kt _ _ _ c
  have kt' := extend_run (erased p) kt kc _ _ _ t
  rw [Nat.add_comm kt kc] at kt'
  refine ⟨kc+kt+1, ?_⟩
  apply Eq.trans (call_step (erased p) (kc+kt) id d args f.erase s returned post next params v tail
    (by simp [erased,target]) inputs fits both copy dest)
  exact kt'

theorem block_sound (trace : Block p body s out) : Sim (erased p) (eraseBlock body) s out := by
  refine Block.rec
    (motive_1 := fun c fr r _ => Sim (erased p) (eraseBlock c) fr r)
    (motive_2 := fun c fr r _ => Sim (erased p) [eraseStmt c] fr r)
    (motive_3 := fun h o b fr r _ => Sim (erased p) [.loop (eraseBlock h) o.erase (eraseBlock b)] fr r)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ trace
  · intro s; exact exact_sim (empty _ _)
  · intro _ _ _ _ _ _ _ x y; exact concat x y
  · intro _ _ _ _ _ _ x; exact cut x
  · intro _ _ _ _ _ h d
    exact exact_sim (fun fuel tail => let_step _ fuel _ _ _ _ _ tail (RuntimeRvalue.eval_erases h) d)
  · intro _ _ _ _ _ h d
    exact exact_sim (fun fuel tail => assign_step _ fuel _ _ _ _ _ tail h d)
  · intro _ _ _ _ _ _ _ _ h base dest
    exact exact_sim (fun fuel tail => bounds_from_frame _ fuel _ _ _ _ _ _ _ _ tail h base dest)
  · intro _ _ _ _ _ _ test _ chosen
    apply choose _ _ test
    simpa only [apply_ite eraseBlock] using chosen
  · intro _ _ _ _ _ _ path; exact path
  · intro _ _ _ h; exact exact_sim (ret _ _ _ _ h)
  · intro _ _ _ _ _ _ _ _ _ _ target inputs fits _ copy dest body
    exact invoke target inputs fits body copy dest
  · intro _ _ _ _ _ _ _ h
    exact unroll (cut h)
  · intro _ _ _ _ _ _ test h
    apply unroll (concat h _)
    apply choose _ _ test
    exact exact_sim (empty _ _)
  · intro _ _ _ _ _ _ _ _ test _ h b
    apply unroll (concat h _)
    apply choose _ _ test
    exact cut b
  · intro _ _ _ _ _ _ _ _ test _ _ h b again
    apply unroll (concat h _)
    apply choose _ _ test
    exact concat b again

/-- A finite typed execution returning true supplies the evaluator acceptance
hypothesis used by the matrix theorem, without specifying or trusting fuel. -/
theorem acceptance (p : Program) (id : Nat) (f : TypedFn) (params : List Value) (out : Slots)
    (lookup : p id = some f) (fits : params.length ≤ f.locals.length)
    (trace : Block p f.body (setup f.locals.length params) (.returned (.flag true) out)) :
    ∃ fuel, observe (erased p) fuel id (params.map Value.erase) none = some (.flag true, none) := by
  obtain ⟨fuel, ran⟩ := block_sound trace [] (.flag true, erase out) rfl
  rw [List.append_nil] at ran
  refine ⟨fuel, ?_⟩
  have lookup' : erased p id = some f.erase := by simp [erased,lookup]
  simp only [observe,lookup']
  change (CoreExec.bind f.erase (params.map Value.erase) >>= _) = _
  rw [setup_erases f.erase params fits]
  change (run (erased p) fuel (erase (setup f.locals.length params)) (eraseBlock f.body) >>= _) = _
  rw [ran]
  rfl

end NativeProof.RuntimeTrace
