import HostTypedForkSteps
namespace Makoto.S1.Cooperative.Network.Typed.Fork
open Schema
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

variable {C V : Type} {cur : Raw.Cursor C} {p : Schema.Program} {b : Raw.Budget}
    {codes : Codes V} {x : System C V} {cfg : Raw.Config C} {a : Answer V}
    {fid : Nat} {s : Pool V}

variable [DecidableEq V] {id : Nat}

def waiting (m : Meta V) (id : Nat) := {m with wait := .join id}

def picked (s : Pool V) (id : Nat) : Pool V :=
  {s with current := {id}, rest := [⟨waiting s.current id,()⟩], spent := s.spent + 1}

private theorem dispatch (live : s.stop = .live) (clear : s.locks = [])
    (fresh : s.current.id < id) (rest : s.rest = [⟨{id},()⟩])
    (target : a.arg = id) :
    transit codes {s with spent := s.spent+1} a (.sync .TaskJoin) .switched .yield =
      picked s id := by
  have sorted : List.mergeSort ([⟨waiting s.current id,()⟩,⟨{id},()⟩] : Queue Unit V)
      (fun i j => i.status.id ≤ j.status.id) =
      [⟨waiting s.current id,()⟩,⟨{id},()⟩] := by
    apply List.mergeSort_of_pairwise
    simp [waiting,Nat.le_of_lt fresh]
  simp only [transit,effect,sync,target,joinOrDetach,rest,List.find?_cons,beq_self_eq_true,
    ↓reduceIte,live,save]
  unfold waiting at sorted
  rw [sorted]
  simp [picked,waiting,schedule,clear,pick,ready,parked,record,clock,Nat.ne_of_lt fresh,live]

theorem waitingOn (pending : Pending cur p fid id x) (atPC : x.stack x.pool.current.id = some cfg)
    (what : command cur p cfg = .sync .TaskJoin) (paid : a.localStep.failed = false)
    (room : x.pool.spent + 1 ≤ b.steps) (target : a.arg = id) :
    let y := tick cur p b codes x a
    y.pool = picked x.pool id ∧ y.stack id = Raw.beginAt cur p fid ∧
    y.stack x.pool.current.id = some (event cur p b x.pool cfg a).state := by
  obtain ⟨live,clear,fresh,_,_,rest,child⟩ := pending
  obtain ⟨charge,step⟩ := issued (p := p) (cfg := cfg) (cur := cur) (.inr what) paid room
  rw [what] at step
  change (event cur p b x.pool cfg a).status = .switched ∧
    (event cur p b x.pool cfg a).mark = .yield at step
  rw [committed live atPC,what]
  simp [commit,step.1,step.2,charge,dispatch live clear fresh rest target,stacks,
    Nat.ne_of_gt fresh,child]

#print axioms waitingOn
end Makoto.S1.Cooperative.Network.Typed.Fork
