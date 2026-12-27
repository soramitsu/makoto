import EchoRecordRun

/-! Concrete execution of the checked record fragment in an ordinary
    activation with an arbitrary suspended caller. The bound includes
    branch pops, even though they consume no ticks. -/
namespace Makoto.S1.EchoLock.Record
open Schema Raw Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

abbrev State := Calls.State
abbrev C := Raw.Config Raw.Block
abbrev K := Spine Raw.Block
def finish (p : Schema.Program) (f : Func) (b : Budget) (n : Nat) (c : C) (s : State)
    (v : V) : Prop :=
  ∃ out, drive source Calls.engine p f b n c s = .success out ∧ out.value = Full.unit ∧
    out.memory.live.store.locals[0]? = some v

def cursor (up : Raw.Frame Raw.Block) (k : K) (ticks : Nat) : C :=
  ⟨⟨16,k,false,false⟩,[up],ticks⟩

def targets : Calls.Targets := [(0,some ⟨0,[]⟩)]
def memory (a : Calls.Act) (room : Nat) (s : Store) : State :=
  ⟨⟨16,s,[],targets,none⟩,Calls.noInput,[a],room⟩

variable {p : Schema.Program} {f g : Func} {s t : Store} {n m ticks room : Nat}
  {up : Raw.Frame Raw.Block} {k : K} {a : Calls.Act} {v : V}
  {b : Budget} {c d : C} {r z : State} {adv : Raw.Advice}
  {xs : Raw.Block}

theorem beforeStep
    (eff : effectAt source Calls.engine p f r c.live.stack = .ok {data := z,advice := adv})
    (shape : Calls.shape p z = true)
    (step' : (Raw.step source p b adv c).status = .running ∧ (Raw.step source p b adv c).state = d)
    (ok : finish p f b n d z v) : finish p f b (n+1) c r v := by
  obtain ⟨out,ran,ret,slot⟩ := ok
  have free := unspent (.inl step'.1)
  have fine : Calls.engine.shape p f z = true := shape
  unfold finish
  rw [drive]
  simp only [free,Bool.false_eq_true,ite_false,eff,fine,ite_true,step'.1,step'.2,ran]
  exact ⟨_,rfl,ret,slot⟩

def fitsCaller (p : Schema.Program) (a : Calls.Act) : Prop :=
  ∃ g, p.fns[a.fid]? = some g ∧ typed p g a.store = true

theorem shape (fn : p.fns[16]? = some g) (saved : fitsCaller p a) (ok : typed p g t = true) :
    Calls.shape p (memory a room t) = true := by
  obtain ⟨h,idx,ty⟩ := saved
  simp [Calls.shape,Calls.State.acts,memory,fn,idx,ok,ty]

private theorem localEffect {stmt : Stmt} {tail : Raw.Block}
    (fn : p.fns[16]? = some g)
    (kind : direct stmt.kind ∨ ∃ op yes no, stmt.kind = .If op yes no)
    (did : Calls.inside g s stmt.kind = .ok {data := t, advice := adv}) :
    effectAt source Calls.engine p f (memory a room s) (.block (stmt::tail)::k) =
      .ok {data := memory a room t,advice := adv} := by
  change Calls.perform p (memory a room s) stmt.kind = _
  have free : ((Calls.touched stmt.kind).all fun l => !(memory a room s).live.views.contains l) = true :=
    List.all_eq_true.mpr fun _ _ => rfl
  simp only [Calls.perform,show (memory a room s).live.fid = 16 from rfl,fn,must,free,require,
    bind,Except.bind,ite_true]
  cases stmt with
  | mk op i sp =>
    cases op <;> simp [direct] at kind <;>
      simp only [show (memory a room s).live.store = s from rfl,did] <;> rfl

theorem Exec.output (run : Exec p g xs s t n) : typed p g t = true := by
  induction run <;> assumption

theorem Exec.finish (fn : p.fns[16]? = some g) (saved : fitsCaller p a)
    (run : Exec p g xs s t n) {tail : Raw.Block}
    (steps : ticks+n ≤ b.steps) (fuel : n ≤ m)
    (later : ∀ j l, j ≤ ticks+n → m-n ≤ l →
      finish p f b l (cursor up (.block tail::k) j) (memory a room t) v) :
    finish p f b m (cursor up (.block (xs++tail)::k) ticks) (memory a room s) v := by
  induction run generalizing ticks m tail k with
  | @atom s t stmt simple did ok =>
    cases m with
    | zero => omega
    | succ m =>
      have plan : Raw.plan p {} stmt = .next := by
        cases stmt with
        | mk op i sp => cases op <;> first | rfl | contradiction
      refine beforeStep (adv := {}) (localEffect (stmt := stmt) fn (.inl simple) did)
        (shape fn saved ok) ?_ (later (ticks+1) m (by omega) (by omega))
      simp only [cursor,List.cons_append,List.nil_append,Raw.step,dispatch,source,uncons,fetch,
        Bool.and_false,Bool.false_eq_true,ite_false,show ¬ ticks+1 > b.steps by omega,plan]
      exact ⟨rfl,rfl⟩
  | @branch s t i n sp test yes no bit did typed body ih =>
    cases m with
    | zero => omega
    | succ m =>
      let stmt : Stmt := ⟨.If test yes no,i,sp⟩
      let code := if bit then yes else no
      refine beforeStep (adv := {condition := bit})
        (localEffect (stmt := stmt) fn (.inr ⟨_,_,_,rfl⟩) did) (shape fn saved typed)
        (d := cursor up (.block code::.block tail::k) (ticks+1)) ?_ ?_
      · simp only [cursor,List.cons_append,List.nil_append,Raw.step,dispatch,source,uncons,fetch,
          Bool.and_false,Bool.false_eq_true,ite_false,show ¬ ticks+1 > b.steps by omega]
        cases bit <;> exact ⟨rfl,rfl⟩
      · have ty : Raw.Full.typed p g t = true := by
          exact body.output
        rw [← List.append_nil code]
        refine ih (by omega) (by omega) ?_
        intro j l lt enough
        cases l with
        | zero => omega
        | succ l =>
          exact beforeStep (adv := {}) rfl (shape fn saved ty) ⟨rfl,rfl⟩
            (later j l (by omega) (by omega))
  | @append _ _ _ left right n l _ _ ih₁ ih₂ =>
    rw [List.append_assoc]
    refine ih₁ (by omega) (by omega) ?_
    intro j fuel' hj enough
    refine ih₂ (by omega) (by omega) ?_
    intro j' fuel'' hj' enough'
    exact later _ _ (by omega) (by omega)
  | pad _ _ ih =>
    refine ih (by omega) (by omega) ?_
    intro j fuel' hj enough
    exact later _ _ (by omega) (by omega)

end Makoto.S1.EchoLock.Record
