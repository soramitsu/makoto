import NestedLoanProgramTable

/-! A projected table alone cannot establish safety. The three real
negative bodies fail the structural rules at different steps. -/
namespace Makoto.S1.Loans.Nested.Fixture.Bridge
open Regions.Core

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

theorem wp_source {env : Environment} {caller : Caller} {tail : Body}
    {id : Nat} {ls : Regions.Core.Locals} {s : Frame} {post : Post (Option Frame) Value}
    (ok : wp env caller (emit id ls tail) post (some s)) :
    ∃ t, run id ls s = some t ∧ wp env caller tail post (some t) := by
  induction ls generalizing s with
  | nil => exact ⟨s,rfl,ok⟩
  | cons a rest ih =>
    obtain ⟨n,cmd⟩ := a
    rw [emit,wp,wp_checked] at ok
    obtain ⟨_,exec,ok⟩ := ok
    rw [step] at exec
    cases h : execute ⟨id,n⟩ s cmd with
    | error => rw [h] at exec; contradiction
    | ok u =>
      rw [h] at exec
      cases exec
      rw [run,h]
      exact ih ok

theorem necessary {ctx : Context} {copy : Bool} {hi pos : Nat}
    (goals : AllGoals (program ctx copy (code copy hi pos))) (x y : Row) :
    ∃ t e, run 6 (code copy hi pos).setup (input x y) = some t ∧
      (call (code copy hi pos)).enter (some t) = some e ∧ HelperPre copy (some e) := by
  let f := code copy hi pos
  have proof := goals 6 (some (input x y)) ⟨x,y,rfl⟩
  change wp _ _ (emit 6 f.setup (.seq (call f).code finish)) _ _ at proof
  obtain ⟨t,started,siteOk⟩ := wp_source proof
  rw [wp] at siteOk
  have good : ((call f).enter (some t)).isSome = true := siteOk.1
  obtain ⟨e,opened⟩ := Option.isSome_iff_exists.mp good
  have child : HelperPre copy ((call f).enter (some t)) := (siteOk.2 _ rfl).1
  rw [opened] at child
  exact ⟨t,e,started,opened,child⟩

private def row : Row := ⟨0,0,0,0,0,0,0⟩

theorem noOverlap (ctx : Context) : ¬ AllGoals (program ctx false (code false 2 1)) := by
  intro h
  obtain ⟨t,e,start,opened,_⟩ := necessary h row row
  let s := (run 6 (code false 2 1).setup (input row row)).getD (fun _ => none)
  have done : run 6 (code false 2 1).setup (input row row) = some s := rfl
  rw [Option.some.inj (start.symm.trans done)] at opened
  have fail : (call (code false 2 1)).enter (some s) = none := rfl
  rw [fail] at opened
  contradiction

theorem noPastEnd (ctx : Context) : ¬ AllGoals (program ctx false (code false 2 6)) := by
  intro h
  obtain ⟨t,e,start,_⟩ := necessary h row row
  have fail : run 6 (code false 2 6).setup (input row row) = none := rfl
  rw [fail] at start
  contradiction

theorem noEmpty (ctx : Context) : ¬ AllGoals (program ctx true (code true 0 2)) := by
  intro h
  obtain ⟨t,e,start,opened,a,d,b,c,slot,_,_,pre⟩ := necessary h row row
  let s := (run 6 (code true 0 2).setup (input row row)).getD (fun _ => none)
  have done : run 6 (code true 0 2).setup (input row row) = some s := rfl
  rw [Option.some.inj (start.symm.trans done)] at opened
  have entry : (call (code true 0 2)).enter (some s) = some (args [] [0,0] 0 0) := rfl
  have eq := congrFun (Option.some.inj (entry.symm.trans (opened.trans slot))) 0
  cases a with
  | nil => exact Nat.lt_irrefl 0 (pre rfl).1
  | cons x xs =>
    change some (Value.array []) = some (.array (byte x :: xs.map byte)) at eq
    cases eq

end Makoto.S1.Loans.Nested.Fixture.Bridge
