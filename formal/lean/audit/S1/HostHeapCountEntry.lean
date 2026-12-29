import HostHeapCountBody

/-! One depth level suffices. The number of charged steps and allocation
    draws are exact even when every request fails. Only the length of
    the unused name supply depends on how many requests succeeded. -/
namespace Makoto.S1.HostReserve.VC.Count
open Schema Raw Full HostLive HostBox
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192

def budget (n : Nat) : Budget := ⟨6*n+5,1⟩
def fuel (n : Nat) := 10*n+7

def input (e : Context) (n next : Nat) : Input :=
  ⟨e.fid,[num e.value],budget e.value,n,next,e.world,e.input⟩

def result (e : Context) (next : Nat) : Contract :=
  fun _ _ c s v => v = num 0 ∧ c.ticks = 6*e.value+5 ∧ s.next = next+e.value

variable {p : Schema.Program} {f : Func} {h : Header} {e : Context} {obs : Obs}
  {n next : Nat} {bytes : List UInt8}

theorem generated (ok : Active p f h e)
    (good : Static.Admissible p f [num e.value]) (enough : fuel e.value ≤ n) :
    VC.conditions p (input e n next) obs false (result e next) := by
  let j : Job := ⟨p,f,obs,budget e.value,e,next+e.value⟩
  let c := j.cfg 0 (h.outer 0)
  let store : Store := ⟨[num e.value,Full.empty,Full.empty,Full.empty,Full.empty],[],[]⟩
  have len : f.locals.length = 5 := by
    have count := congrArg List.length ok.types
    rw [List.length_map] at count
    exact count
  have first : beginAt machine p e.fid = some c := by
    simp only [beginAt,ok.index,ok.code,Option.bind_eq_bind,Option.bind_some]
    rfl
  have prep : Calls.prepare p f [num e.value] = some store := by
    have ready := StaticFlow.initialized ok.declared good
    rw [len] at ready
    exact ready
  let a := input e n next
  let r : Pool := ⟨next,(boot a f store).stock,[]⟩
  have started : boot a f store = initial e r := by
    unfold r
    simp only [boot,Calls.boot,Calls.loansOf,Calls.mutsOf,Calls.viewsOf,ok.params]
    rfl
  refine ⟨Nat.zero_lt_one,f,c,store,ok.index,first,prep,?_⟩
  rw [started]
  have count : r.stock.length = n := List.length_range'
  exact execute (j := j) ok rfl rfl (by unfold fuel at enough; change e.value ≤ _; omega) enough

theorem fromBytes (read : Raw.decodeAll bytes = some p) (ok : Active p f h e)
    (good : Static.Admissible p f [num e.value]) (enough : fuel e.value ≤ n) :
    (∀ q, Raw.Represents bytes q ↔ q = p) ∧
    VC.satisfies p (input e n next) obs false (result e next) :=
  ⟨Raw.uniqueAt read,VC.functionIff.mp (generated ok good enough)⟩

theorem goals [Raw.Full.Goal.Meaning] (ok : Active p f h e)
    (good : Static.Admissible p f [num e.value]) :
    Package.goals p (input e 0 next) obs false (Package.promises [num e.value]) := by
  have enough : fuel e.value ≤ Bound.threshold (budget e.value) := by
    simp only [fuel,Bound.threshold,budget]
    omega
  have cert := VC.functionIff.mp (generated (obs := obs) (next := next) ok good enough)
  obtain ⟨depth,g,c,t,idx,first,prep,all⟩ := cert
  change p.fns[e.fid]? = some g at idx
  rw [ok.index] at idx
  cases idx
  apply VC.functionIff.mpr
  refine ⟨depth,f,c,t,ok.index,first,prep,fun oracle tape => ?_⟩
  have single := all oracle tape
  dsimp only at single ⊢
  let a := input e (Bound.threshold (budget e.value)) next
  rw [show Bound.atFuel (input e 0 next) (Bound.threshold (input e 0 next).budget) = a from rfl]
  cases endAt : HostReserve.enter p (actual a oracle tape) with
  | rejected => rw [endAt] at single; exact single
  | success out =>
    rw [endAt] at single
    refine ⟨single.1,?_,single.2.2⟩
    have zero : out.value = num 0 := single.2.1.1
    rw [zero]
    exact Bounded.source (p := p) (args := [num e.value])
      (t := out.memory.host.calls.live.store) ok.claims

#print axioms generated
#print axioms fromBytes
#print axioms goals

end Makoto.S1.HostReserve.VC.Count
