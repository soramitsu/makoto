import HostProjectedCallsInventory

/-! The same bounded all-decisions search works through arbitrary
    call chains. Ordinary transfers never inspect the heap oracle. -/
namespace Makoto.S1.HostReserve.Projected.CallsFlow
open Schema Raw Full HostLive HostBox StaticBox
open StaticBox.Lap.Nested
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {st u v w inv back : Static.St}
    {op : StmtKind} {site tick depth n : Nat} {loc : Schema.Span} {post : Option Static.St}
    {xs ys code : Block} {cond : Schema.Operand} {l : Raw.Loop}
variable {g root : Func} {ids : List Nat} {i j : Nat} {dst : Option Nat} {args : List Arg}
    {ghosts : List Spec} {x y : Window} {k : Spine Window}
variable {obs : Machine.Obs} {a : Request obs} {m z : HostBox.Memory obs}
    {saved : List (Raw.Frame Window)} {L : Nat → Nat} {fid : Nat} {c : Config Window}

open Flow (asks cover)

theorem firstEffect {stmt : Schema.Stmt} (checked : Code p ids f st (stmt :: code) post)
    (oracle : Heap.Oracle) (m : HostBox.Memory obs) :
    perform oracle p m stmt.kind =
      perform (fun _ => extra stmt.kind && oracle m.next) p m stmt.kind := by
  obtain ⟨op,i,sp⟩ := stmt
  obtain ⟨d,ok⟩ := checked
  cases d with
  | zero => contradiction
  | succ d =>
    simp only [check] at ok
    split at ok <;> try rfl
    obtain ⟨_,pass,_⟩ := Option.bind_eq_some_iff.mp ok
    rcases localCases pass with atom | ⟨_,_,_,_,_,rfl,_,fn,plain,_⟩
    · exact decision atom oracle m
    rw [direct fn plain,direct fn plain]

theorem localEffect (route : Route p ids f st k) (oracle : Heap.Oracle) (m : HostBox.Memory obs)
    (root : Func) :
    effectAt machine (engine obs oracle) p root m k =
      effectAt machine (engine obs (fun _ => asks k && oracle m.next)) p root m k := by
  cases route with
  | top | head | body => rfl
  | @block w tail _ _ _ sub checked next =>
    cases found : machine.fetch w with
    | none => simp only [effectAt,found]
    | some pair =>
      obtain ⟨stmt,y⟩ := pair
      have current := machine.current w
      rw [found] at current
      cases pos : machine.rest w with
      | nil => rw [pos] at current; contradiction
      | cons item rest =>
        rw [pos] at current checked
        simp only [Option.map_some,uncons,Option.some.injEq,Prod.mk.injEq] at current
        cases current.1
        simp only [effectAt,asks,found,Option.any_some]
        exact firstEffect checked oracle m

theorem covered (ready : Ready p ids root a c m)
    (checked : cover obs p root a.budget (n+1) c m = true) :
    spent machine a.budget c = false ∧
    ∃ d, effectAt machine (engine obs a.oracle) p root m c.live.stack = .ok d ∧
      (d.result = none →
        cover obs p root a.budget n (Raw.step machine p a.budget d.advice c).state d.data = true) := by
  obtain ⟨f,L,st,fid,saved,tick,k,rfl,_,route⟩ := ready
  let c := pc fid saved tick k
  simp only [cover,Bool.and_eq_true,Bool.not_eq_true'] at checked
  let rest := cover obs p root a.budget n
  have trial : Flow.attempt p root a.budget c m rest (asks k && a.oracle m.next) = true := by
    cases flag : asks k && a.oracle m.next with
    | false => exact checked.1.2
    | true =>
      have yes := (Bool.and_eq_true_iff.mp flag).1
      simpa [pc,frame,yes] using checked.2
  refine ⟨checked.1.1,?_⟩
  unfold Flow.attempt at trial
  split at trial <;> try contradiction
  rename_i d hit
  refine ⟨d,(localEffect route a.oracle m root).trans hit,?_⟩
  intro no
  rw [no] at trial
  exact trial

#print axioms firstEffect
#print axioms localEffect
#print axioms covered
end Makoto.S1.HostReserve.Projected.CallsFlow
