import HostProjectedGoalReturn

/-! Generate the source parameter and PC for each possible final
    return. A provably false condition needs only the untaken arm. -/
namespace Makoto.S1.HostReserve.Projected.Post
open Schema Raw Full HostLive HostBox Controls
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g root : Func} {s t : Store} {i j k n fid depth r : Nat}
    {op : StmtKind} {o : Schema.Operand} {c : Config Window} {stack : Spine Window}
    {obs : Machine.Obs} {a : Request obs} {m z : HostBox.Memory obs} {d : HostBox.Change obs}
    {ids : List Nat} {hint : Option Nat} {args : List Full.Value} {oracle : Heap.Oracle}
    {v w : Full.Value} {src env : Lengths.Origin}

abbrev Visit := Config Window → Option Nat → Lengths.Origin → Option (List Path)

def follow (p : Schema.Program) (c : Config Window) (hint : Option Nat)
    (env : Lengths.Origin) (more : Visit) (b : Bool) : Option (List Path) :=
  let e := next p c b
  match e.status with
  | .running => more e.state (carry p hint c.live.stack) (advance p env c.live.stack)
  | .returned => (target env c.live.stack).map (fun x => [x])
  | _ => none

def generate (p : Schema.Program) : Nat → Visit
  | 0,_,_,_ => none
  | n+1,c,hint,env => do
    let ask ← choices hint c.live.stack
    let visit := follow p c hint env (generate p n)
    let left ← visit false
    if ask then return left ++ (← visit true)
    return left

variable {paths : List Path} {b : Bool}

theorem branch (ok : generate p (n+1) c hint env = some paths)
    (selected : b = true → choices hint c.live.stack = some true) :
    ∃ ys, follow p c hint env (generate p n) b = some ys ∧ ys ⊆ paths := by
  simp only [generate,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨ask,test,left,entered,rest⟩ := ok
  cases ask
  · cases rest
    cases b
    · exact ⟨_,entered,List.Subset.refl _⟩
    cases test.symm.trans (selected rfl)
  · simp only [if_true,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at rest
    obtain ⟨right,also,rfl⟩ := rest
    cases b
    · exact ⟨left,entered,fun _ h => List.mem_append_left _ h⟩
    exact ⟨right,also,fun _ h => List.mem_append_right _ h⟩

theorem more (ok : generate p (n+1) c hint env = some paths)
    (selected : b = true → choices hint c.live.stack = some true)
    (running : (next p c b).status = .running) :
    ∃ ys, generate p n (next p c b).state (carry p hint c.live.stack)
      (advance p env c.live.stack) = some ys ∧ ys ⊆ paths := by
  obtain ⟨ys,enter,sub⟩ := branch ok selected
  exact ⟨ys,by simpa [follow,running] using enter,sub⟩

theorem exit (ok : generate p (n+1) c hint env = some paths)
    (selected : b = true → choices hint c.live.stack = some true)
    (endAt : (next p c b).status = .returned) :
    ∃ path ∈ paths, target env c.live.stack = some path := by
  obtain ⟨ys,enter,sub⟩ := branch ok selected
  simp only [follow,endAt,Option.map_eq_some_iff] at enter
  obtain ⟨path,hit,rfl⟩ := enter
  exact ⟨path,sub (List.mem_singleton_self _),hit⟩

#print axioms branch
#print axioms more
#print axioms exit
end Makoto.S1.HostReserve.Projected.Post
