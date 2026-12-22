import LoanTraceNested

/-! A source-ordered traced execution for the two-loop release. The
all-input result comes from its own projected Core and typed VC proof.
Only the first release uses the 24-receipt binding in this extension. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Traced
open Fixture (Row)
open Sequence.Demo (atIndex)
open CoreVC.Native.Example.CheckedMixed
set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 12000000

open Structured.Nested (body inner program bytes)

theorem nested_start (n : Nat) (x y u v : Row) (c : Structured.Choice) :
    ∃ t, block merged c.val (.dispatch :: Loop.code.setup)
      ⟨argument n (rows x y u v),[]⟩ = some t ∧ Ready n 0 n t := by
  let arg := argument n (rows x y u v)
  obtain ⟨r,_,empty,resume,exec⟩ := exited (s := arg)
    (x := x) (y := y) (u := u) (v := v) Structured.original rfl
  let t := setSlot (setSlot (bindArray arg (written x y u v)) 2 (some (.num .u8 n)))
    3 (some (.num .u16 0))
  refine ⟨⟨t,[r]⟩,?_,⟨rfl,rfl,x,y,Joint.Dispatch.postLeft y u,Joint.Dispatch.postRight y v,
    rfl,rfl,rfl⟩,by simp [tag,empty,marks]⟩
  have step : perform merged c.val ⟨arg,[]⟩ .dispatch =
      some ⟨bindArray arg (written x y u v),[r]⟩ := by
    simp [perform,(exec _ c.property).1,save,resume]
  exact (show (perform merged c.val ⟨arg,[]⟩ .dispatch).bind
    (block merged c.val Loop.code.setup) = some ⟨t,[r]⟩ from by rw [step]; rfl)

theorem nested_logs {n : Nat} (fit : n ≤ 255) (x y u v : Row) :
    Control.pre (model merged) body
      (post (fun _ t => t.history.map tag = none :: marks n n))
      ⟨argument n (rows x y u v),[]⟩ := by
  intro choice
  obtain ⟨state,setup,ok⟩ := nested_start n x y u v choice
  refine ⟨state,setup,fun k t => ∃ i, k+i = n ∧ Ready n i k t,⟨n,0,rfl,ok⟩,?_⟩
  rintro k ⟨s,log⟩ ⟨i,total,⟨arg,old,a,b,c,d,live⟩,seen⟩ test
  change Loop.Live s k i (rows a b c d) at live
  change s 0 = _ at arg
  change s 5 = _ at old
  change log.map tag = _ at seen
  refine ⟨_,decide (0 < k),phase live log test,?_,?_⟩
  · cases k <;> rfl
  cases k with
  | zero =>
    have eq : i = n := by omega
    subst i
    intro order
    obtain ⟨r,tagged,tail⟩ := finish (Loop.keep live false) log order
    refine ⟨_,tail,_,live.2.2,?_⟩
    change (r::log).map tag = none :: marks n n
    simp [tagged,seen]
  | succ k =>
    intro order
    obtain ⟨r,tagged,step⟩ := iterate (Loop.keep live true) (by omega) log order
    let next := Loop.advanced (Loop.head s true) k (i+1) (written a b c d)
    have good : Loaded n (i+1) k next :=
      ⟨arg,rfl,a,b,Joint.Dispatch.postLeft b c,Joint.Dispatch.postRight b d,(Loop.stable ..).1⟩
    have past : Loop.head s true 5 = liveResult i (k+1) := old
    refine ⟨⟨next,r::log⟩,step,inner_path (i := i) (n := n) (k := k) (log := r::log)
      (by omega) (by omega) good (by simp [tagged,past,seen]) ?_ ?_⟩
    · exact fun _ h => ⟨k,Nat.lt_succ_self _,i+1,by omega,h⟩
    exact fun _ h => ⟨k,Nat.lt_succ_self _,i+1,by omega,h⟩

def visits (n : Nat) := if n = 0 then 2 else 2*n+1

theorem nested {p : Schema.Program}
    (same : Windows.CoreBytes.Projected Structured.Nested.bytes Schema.decode p)
    {n : Nat} (fit : n ≤ 255) (x y u v : Row) (o : Nat → Structured.Choice) :
    ∃ t : State, ∃ i, Execution p 9 13 (argument n (rows x y u v)) o (some (.num .u16 n)) t i ∧
      Structured.contract n (written x y u v) (some (.num .u16 n)) t.frame ∧
      t.history.map tag = none :: marks n n ∧ t.history.length = visits n ∧
      (t.history.flatMap Record.events).length = 5 * visits n ∧
      ((t.history.flatMap Record.events).filter direct).length = 2 * visits n := by
  cases Structured.Nested.projection.unique same
  have linked := Structured.Nested.linked_services
  obtain ⟨result,t,i,contract,ran⟩ := safe (s := argument n (rows x y u v)) linked
    (Structured.Nested.nested_valid fit x y u v) rfl o
  have value := contract.1
  subst result
  obtain ⟨r,stamped,bound,all⟩ := Control.sound (o := o) (i := 0) (nested_logs fit x y u v)
  obtain ⟨limit,success⟩ := ran.eval
  have eq := (success (max limit bound) (by omega)).1
  simp [run,Structured.Nested.parsed,service_model linked,all (max limit bound) (by omega)] at eq
  subst r
  change t.history.map tag = _ at stamped
  have len := congrArg List.length stamped
  rw [List.length_map,List.length_cons,length_marks] at len
  have size : t.history.length = visits n := by unfold visits; split <;> omega
  obtain ⟨more,empty⟩ := number ran.safe
  rw [size] at more empty
  exact ⟨t,i,ran,contract,stamped,size,more,empty⟩

end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Traced
