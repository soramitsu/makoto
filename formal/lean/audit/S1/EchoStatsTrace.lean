import EchoRecordDrive
import HostConditionFunction

/-! Lift checked local traces to the mixed host interpreter. The allowance
    includes both the entry into an arm and the administrative block pop.
    An earlier fuel or step boundary is admitted only in the limited run. -/
namespace Makoto.S1.HostLive.StaticFlow.StatsTrace
open Schema Raw Full Machine.VC
open EchoLock.Record
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000

structure Request where
  p : Schema.Program
  g : Func
  i : Nat
  input : Calls.Oracle
  obs : Machine.Obs
  world : Effects.World
  budget : Budget
  limited : Bool
  post : Store → Full.Value → Prop
  fn : p.fns[i]? = some g
  views : Calls.viewsOf g = []

def Request.boot (q : Request) (s : Store) := Calls.boot q.g q.i s q.budget q.input

def Request.cursor (q : Request) (k : Spine Raw.Block) (ticks : Nat) : Config Raw.Block :=
  ⟨⟨q.i,k,false,false⟩,[],ticks⟩

def At (q : Request) (fuel ticks : Nat) (k : Spine Raw.Block) (s : Store) :=
  generate source q.p q.g q.obs q.budget q.limited (fun _ m _ => q.post m.live.store)
    fuel (q.cursor k ticks) (q.boot s) q.world

variable {q : Request} {s t : Store} {n ticks m : Nat} {tail xs : Raw.Block}
  {k h : Spine Raw.Block} {stmt : Stmt} {adv : Advice}

private theorem shape (q : Request) (ok : typed q.p q.g t = true) :
    Calls.shape q.p (q.boot t) = true := by
  simp [Request.boot,Calls.boot,Calls.shape,Calls.State.acts,q.fn,ok]

private theorem next (kind : direct stmt.kind ∨ ∃ op yes no, stmt.kind = .If op yes no)
    (did : Calls.inside q.g s stmt.kind = .ok {data := t,advice := adv})
    (ok : typed q.p q.g t = true)
    (steps : q.limited = false → ticks+1 ≤ q.budget.steps)
    (move : ∀ _ : ticks+1 ≤ q.budget.steps,
      let d := Raw.step source q.p q.budget adv (q.cursor (.block (stmt::tail)::k) ticks)
      d.status = .running ∧ d.state = q.cursor h (ticks+1))
    (later : At q m (ticks+1) h t) :
    At q (m+1) ticks (.block (stmt::tail)::k) s := by
  have plain : Machine.marked q.p stmt.kind = false := by
    cases stmt with
    | mk op site sp => cases op <;> simp [direct] at kind <;> rfl
  have act : Calls.perform q.p (q.boot s) stmt.kind = .ok ⟨q.boot t,adv,none⟩ := by
    have free : ((Calls.touched stmt.kind).all fun l => !(q.boot s).live.views.contains l) = true := by
      simp [Request.boot,Calls.boot,q.views]
    simp only [Calls.perform,show (q.boot s).live.fid = q.i from rfl,q.fn,must,free,
      require,bind,Except.bind,ite_true]
    cases stmt with
    | mk op site sp =>
      cases op <;> simp [direct] at kind <;>
        simp only [show (q.boot s).live.store = s from rfl,did] <;> rfl
  have room : (spent source q.budget (q.cursor (.block (stmt::tail)::k) ticks)) =
      decide (q.budget.steps ≤ ticks) := rfl
  rw [At,generate,Machine.VC.step,room]
  split
  · rename_i short
    have short' := of_decide_eq_true short
    cases yes : q.limited with
    | true => rfl
    | false => have := steps yes; omega
  · rename_i enough
    have room' : ticks+1 ≤ q.budget.steps := Nat.lt_of_not_ge (of_decide_eq_false (by simpa using enough))
    have done := move room'
    have unmarked : markedAt source q.p (q.cursor (.block (stmt::tail)::k) ticks).live.stack = none :=
      by simp [markedAt,Request.cursor,source,uncons,plain]
    rw [unmarked]
    change follow source _ _ _ _ _ _ _ (Calls.perform _ _ _)
    rw [act,follow,done.1,done.2]
    exact ⟨shape q ok,later⟩

private theorem pop (ok : typed q.p q.g s = true) (later : At q m ticks k s) :
    At q (m+1) ticks (.block []::k) s := by
  rw [At,generate,Machine.VC.step]
  exact ⟨shape q ok,later⟩

private theorem trace (run : Exec q.p q.g xs s t n)
    (enough : q.limited = false → ticks+n ≤ q.budget.steps ∧ n ≤ m)
    (later : ∀ j l, j ≤ ticks+n → m-n ≤ l → At q l j (.block tail::k) t) :
    At q m ticks (.block (xs++tail)::k) s := by
  induction run generalizing ticks m tail k with
  | @atom s t stmt simple did ok =>
    cases m with
    | zero =>
      cases yes : q.limited with
      | true => exact yes
      | false => have := enough yes; omega
    | succ m =>
      have plan : Raw.plan q.p {} stmt = .next := by
        cases stmt with
        | mk op i sp => cases op <;> first | rfl | contradiction
      refine next (adv := {}) (stmt := stmt) (.inl simple) did ok (fun no => (enough no).1)
        ?_ (later (ticks+1) m (by omega) (by omega))
      intro room
      simp only [Request.cursor,Raw.step,dispatch,source,uncons,fetch,Bool.and_false,
        Bool.false_eq_true,ite_false,show ¬ ticks+1 > q.budget.steps by omega,plan]
      exact ⟨rfl,rfl⟩
  | @branch s t i n sp test yes no bit did typed body ih =>
    cases m with
    | zero =>
      cases h : q.limited with
      | true => exact h
      | false => have := enough h; omega
    | succ m =>
      let stmt : Stmt := ⟨.If test yes no,i,sp⟩
      let code := if bit then yes else no
      refine next (adv := {condition := bit}) (stmt := stmt) (.inr ⟨_,_,_,rfl⟩) did typed
        (h := .block code::.block tail::k) (fun h => by have := enough h; omega) ?_ ?_
      · intro room
        simp only [Request.cursor,Raw.step,dispatch,source,uncons,fetch,Bool.and_false,
          Bool.false_eq_true,ite_false,show ¬ ticks+1 > q.budget.steps by omega]
        cases bit <;> exact ⟨rfl,rfl⟩
      · have ty := body.output
        rw [← List.append_nil code]
        refine ih (fun h => by have := enough h; omega) ?_
        intro j l lt extra
        cases l with
        | zero =>
          cases h : q.limited with
          | true => exact h
          | false => have := enough h; omega
        | succ l => exact pop ty (later j l (by omega) (by omega))
  | @append _ _ _ left right n l _ _ ih₁ ih₂ =>
    rw [List.append_assoc]
    refine ih₁ (fun h => by have := enough h; omega) ?_
    intro j fuel hj more
    refine ih₂ (fun h => by have := enough h; omega) ?_
    intro a z ha hz
    exact later a z (by omega) (by omega)
  | pad _ le ih =>
    refine ih (fun h => by have := enough h; omega) ?_
    intro j fuel hj extra
    exact later j fuel (by omega) (by omega)

def returned (s : Store) : Option Schema.Operand → Option (Full.Value × Store)
  | none => some (Full.unit,s)
  | some a => readOperand s a

private theorem stop {v : Full.Value} {arg : Option Schema.Operand} {site : Nat} {sp : Schema.Span}
    (read : returned s arg = some (v,t))
    (ok : typed q.p q.g t = true) (finish : Calls.finish q.p (q.boot t) v = true)
    (goal : q.post t v) (enough : q.limited = false → ticks+1 ≤ q.budget.steps ∧ 1 ≤ m) :
    At q m ticks [.block [⟨.Return arg,site,sp⟩]] s := by
  cases m with
  | zero =>
    cases h : q.limited with
    | true => exact h
    | false => have := enough h; omega
  | succ m =>
    let op := StmtKind.Return arg
    let here := q.cursor [.block [⟨op,site,sp⟩]] ticks
    have free : ((Calls.touched op).all fun l => !(q.boot s).live.views.contains l) = true := by
      simp [Request.boot,Calls.boot,q.views]
    have act : Calls.perform q.p (q.boot s) op = .ok {data := q.boot t,result := some v} := by
      simp only [Calls.perform,show (q.boot s).live.fid = q.i from rfl,q.fn,must,free,
        require,bind,Except.bind,ite_true]
      cases arg with
      | none => cases read; rfl
      | some a =>
        change readOperand s a = _ at read
        change (must (readOperand s a) >>= fun d => Calls.answer q.p (q.boot s) d.2 d.1) = _
        rw [read]
        rfl
    have room : spent source q.budget here = decide (q.budget.steps ≤ ticks) := rfl
    rw [At,generate,Machine.VC.step,room]
    split
    · rename_i short
      have short' := of_decide_eq_true short
      cases yes : q.limited with
      | true => rfl
      | false => have := enough yes; omega
    · rename_i fresh
      have can : ticks+1 ≤ q.budget.steps := Nat.lt_of_not_ge (of_decide_eq_false (by simpa using fresh))
      have done : (Raw.step source q.p q.budget {} here).status = .returned := by
        simp only [here,op,Request.cursor,Raw.step,dispatch,source,uncons,fetch,Bool.and_false,
          Bool.false_eq_true,ite_false,show ¬ ticks+1 > q.budget.steps by omega]
        rfl
      change follow source q.p q.budget q.limited _ _ here q.world (Calls.perform q.p (q.boot s) op)
      rw [act,follow,done]
      exact ⟨shape q ok,finish,goal⟩

theorem lifted {v : Full.Value} {arg : Option Schema.Operand} {site : Nat} {sp : Schema.Span}
    {args : List Full.Value} {u : Store}
    (body : q.g.body = some (xs ++ [⟨.Return arg,site,sp⟩]))
    (prep : Calls.prepare q.p q.g args = some s)
    (exec : Exec q.p q.g xs s t n)
    (read : returned t arg = some (v,u))
    (ok : typed q.p q.g u = true) (finish : Calls.finish q.p (q.boot u) v = true)
    (goal : q.post u v) (depth : 0 < q.budget.depth)
    (enough : q.limited = false → n+1 ≤ q.budget.steps ∧ n+1 ≤ m) :
    satisfies q.p q.i args q.input q.obs q.world q.budget m q.limited
      (fun _ _ _ state _ => q.post state.live.store) := by
  let block := xs ++ [⟨.Return arg,site,sp⟩]
  let c : Config Window := ⟨Raw.start machine q.i block,[],0⟩
  have begin' : beginAt machine q.p q.i = some c := by simp [beginAt,q.fn,body,c,block]
  have erase' : erase machine c = q.cursor [.block block] 0 := by
    simp only [erase,c,eraseStart]
    rfl
  have start : At q m 0 [.block block] s := by
    refine trace (tail := [⟨.Return arg,site,sp⟩]) exec (fun h => by have := enough h; omega) ?_
    intro j l bound left
    exact stop read ok finish goal fun h => by have := enough h; omega
  apply functionIff.mp
  refine ⟨depth,?_⟩
  have initial : Machine.VC.initial q.p q.i args = some (q.g,c,s) := by
    simp [Machine.VC.initial,q.fn,begin',prep]
  rw [initial]
  apply equivalent.mpr
  intro tape
  have result := equivalent.mp start tape
  change Machine.VC.accept _ _ (drive machine _ _ _ _ _ c ⟨q.boot s,q.world,tape⟩)
  rw [← erase'] at result
  rw [← simulates] at result
  cases run : drive machine (Machine.engine q.obs) q.p q.g q.budget m c ⟨q.boot s,q.world,tape⟩ <;>
    rw [run] at result <;> exact result

#print axioms lifted
end Makoto.S1.HostLive.StaticFlow.StatsTrace
