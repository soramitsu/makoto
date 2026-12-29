import HostHeapSharedDrive

/-! Entry at an original function id. Initialize from the ordinary
    checked arguments and fresh supply. The table is private to this
    activation and must be empty before any result can escape. -/
namespace Makoto.S1.HostReserve.Shared
open Schema Raw Full Raw.Full.SharedHeap
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def initial (s : Store) (next fuel : Nat) : State := ⟨BoxOracle.initial s next fuel,[]⟩

def enter (p : Schema.Program) (a : Interface) (q : VC.Input) (o : Heap.Oracle) : Result :=
  if q.budget.depth = 0 then .rejected .limit 0 0 else
  match p.fns[q.fid]?,Raw.beginAt machine p q.fid with
  | some f,some c =>
    match Calls.prepare p f q.args with
    | some s => drive machine (engine a o) p f q.budget q.fuel c (initial s q.next q.fuel)
    | none => .rejected .invalid 0 0
  | _,_ => .rejected .invalid 0 0

def visible (q : VC.Input) (f : Func) (s : State) : VC.State :=
  ⟨Calls.boot f q.fid s.data.store q.budget q.input,q.world,s.data.next,[]⟩

/-- An entry proposition in the existing package test interface.
    The host-free path quantifies over the allocation oracle. Each
    cutoff has to be explained by a budget or evaluator fuel shortage. -/
def wrapped (a : Interface) (p : Schema.Program) (q : VC.Input) (limit : Bool)
    (post : VC.Contract) : Prop :=
  0 < q.budget.depth ∧ ∃ f c s, p.fns[q.fid]? = some f ∧ Raw.beginAt machine p q.fid = some c ∧
    Calls.prepare p f q.args = some s ∧ ∀ fuel o,
    let first := initial s q.next fuel
    match enter p a (VC.Bound.atFuel q fuel) o with
    | .rejected why .. => why = .limit ∧ (fuel < 3 ∨ (limit = true ∧ q.budget.steps < 3))
    | .success out =>
      Full.Correct machine (engine a o) p f q.budget c first out ∧
      post p f out.state (visible q f out.memory) out.value ∧
      out.state.ticks = 3 ∧ out.history.length = 3 ∧ out.memory.cells = [] ∧
      out.memory.data.next = q.next+1 ∧
      ∃ used, first.data.stock = used ++ out.memory.data.stock ∧
        used.length = (if o q.next then 1 else 0) ∧
        out.memory.data.store.retired = used ++ s.ids

variable {p : Schema.Program} {f : Func} {a : Interface} {r : Route} {q : VC.Input} {limit : Bool}

theorem opening (ok : select p f a = some r) (idx : p.fns[q.fid]? = some f) :
    Raw.beginAt machine p q.fid = some (atPC q.fid r 0) := by
  simp only [Raw.beginAt,idx,(selection ok).2.1,Option.bind_eq_bind,Option.bind_some]
  rfl

theorem verified [Raw.Full.Goal.Meaning] (ok : select p f a = some r)
    (idx : p.fns[q.fid]? = some f) (args : Static.Admissible p f q.args)
    (noPost : f.ensures = []) (depth : 0 < q.budget.depth)
    (time : limit = false → 3 ≤ q.budget.steps) :
    wrapped a p q limit (VC.Package.promises q.args) := by
  obtain ⟨x,_,prep,fit,live,nodup⟩ := prepared (selection ok).1 args
  have pc := opening ok idx
  refine ⟨depth,f,_,_,idx,pc,prep,?_⟩
  intro fuel o
  simp only [enter,VC.Bound.atFuel,Nat.ne_of_gt depth,if_false,idx,pc,prep]
  cases fuel with
  | zero => exact ⟨rfl,.inl (by decide)⟩
  | succ k =>
    let s := initial (data x) q.next (k+1)
    obtain ⟨id,ids,stock⟩ := List.exists_cons_of_ne_nil
      (List.ne_nil_of_length_pos (by
        change 0 < (List.range' _ (k+1)).length
        simp : 0 < s.data.stock.length))
    have startEq : s = start x q.next (id::ids) := by
      rw [← stock]
      rfl
    have valid : Good s := fresh nodup q.next (k+1)
    rw [startEq] at valid
    rw [show initial (data x) q.next (k+1) = _ from startEq]
    rcases execution (b := q.budget) (fid := q.fid) (o := o) ok fit live valid (k+1) with
      ⟨enough,_,ran⟩|⟨short,site,ticks,ran⟩
    · rw [ran]
      refine ⟨correct ok fit live valid enough,?_,rfl,rfl,rfl,rfl,?_⟩
      · intro c mem
        simp [noPost] at mem
      · cases choice : o q.next
        · exact ⟨[],by simp [answer,stop,start,choice,data,Store.ids,Full.empty,
            Full.Value.owners,Kind.owns]⟩
        · exact ⟨[id],by simp [answer,stop,start,choice,data,Store.ids,Full.empty,
            Full.Value.owners,Kind.owns]⟩
    · rw [ran]
      refine ⟨rfl,?_⟩
      rcases short with h|h
      · exact .inr ⟨by cases limit <;> first | rfl | exact ((Nat.not_le.mpr h) (time rfl)).elim,h⟩
      · exact .inl h

#print axioms verified

end Makoto.S1.HostReserve.Shared
