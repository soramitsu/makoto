import HostHeapAliasDrive

/-! Entry at an original function id. Initialize from the ordinary
    checked arguments and fresh supply. The table is private to this
    activation and must be empty before any result can escape. -/
namespace Makoto.S1.HostReserve.Shared.Alias
open Schema Raw Full Raw.Full.SharedHeap
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def enter (p : Schema.Program) (a : Interface) (q : VC.Input) (o : Heap.Oracle) : Result :=
  if q.budget.depth = 0 then .rejected .limit 0 0 else
  match p.fns[q.fid]?,Raw.beginAt machine p q.fid with
  | some f,some c =>
    match Calls.prepare p f q.args with
    | some s => drive machine (engine a o) p f q.budget q.fuel c (initial s q.next q.fuel)
    | none => .rejected .invalid 0 0
  | _,_ => .rejected .invalid 0 0

/-- An entry proposition in the existing package test interface.
    The host-free path quantifies over the allocation oracle. Each
    cutoff has to be explained by a budget or evaluator fuel shortage. -/
def wrapped (a : Interface) (r : Body) (p : Schema.Program) (q : VC.Input) (limit : Bool)
    (post : VC.Contract) : Prop :=
  0 < q.budget.depth ∧ ∃ f c s, p.fns[q.fid]? = some f ∧ Raw.beginAt machine p q.fid = some c ∧
    Calls.prepare p f q.args = some s ∧ ∀ fuel o,
    let first := initial s q.next fuel
    match enter p a (VC.Bound.atFuel q fuel) o with
    | .rejected why .. => why = .limit ∧ (fuel < frames r (o q.next) ∨ (limit = true ∧ q.budget.steps < ticks r (o q.next)))
    | .success out =>
      Full.Correct machine (engine a o) p f q.budget c first out ∧
      post p f out.state (visible q f out.memory) out.value ∧
      out.value = Full.unit ∧ out.state.ticks = ticks r (o q.next) ∧
      out.history.length = frames r (o q.next) ∧ (∀ s ∈ out.history, Good s) ∧
      out.memory.cells = [] ∧
      out.memory.data.next = q.next+1 ∧
      ∃ used, first.data.stock = used ++ out.memory.data.stock ∧
        used.length = (if o q.next then 1 else 0) ∧
        out.memory.data.store.retired = used ++ s.ids

variable {p : Schema.Program} {f : Func} {a : Interface} {r : Body} {q : VC.Input} {limit : Bool}

theorem opening (sel : Selected p f a r) (idx : p.fns[q.fid]? = some f) :
    Raw.beginAt machine p q.fid = some (point q.fid (machine.start r.code) [] 0) := by
  simp only [Raw.beginAt,idx,sel.fn,Option.bind_eq_bind,Option.bind_some]
  rfl

theorem verified [Raw.Full.Goal.Meaning] (ok : acceptsBody p f a = some r)
    (idx : p.fns[q.fid]? = some f) (args : Static.Admissible p f q.args)
    (noPost : f.ensures = []) (depth : 0 < q.budget.depth)
    (time : limit = false → ticks r true ≤ q.budget.steps) :
    wrapped a r p q limit (VC.Package.promises q.args) := by
  have sel := selected ok
  obtain ⟨x,_,prep,fit,live,nodup⟩ := prepared sel args
  have pc := opening sel idx
  refine ⟨depth,f,_,_,idx,pc,prep,?_⟩
  intro fuel o
  simp only [enter,VC.Bound.atFuel,Nat.ne_of_gt depth,if_false,idx,pc,prep]
  cases fuel with
  | zero => exact ⟨rfl,.inl (Nat.succ_pos _)⟩
  | succ k =>
    let s := initial (store f x) q.next (k+1)
    obtain ⟨id,ids,stock⟩ := List.exists_cons_of_ne_nil
      (List.ne_nil_of_length_pos (by
        change 0 < (List.range' _ (k+1)).length
        simp : 0 < s.data.stock.length))
    have startEq : s = beginState f x q.next (id::ids) := by
      rw [← stock]
      rfl
    have valid : Good s := fresh nodup q.next (k+1)
    rw [startEq] at valid
    rw [show initial (store f x) q.next (k+1) = _ from startEq]
    have reached := execution (fid := q.fid) (o := o) sel fit live valid q.budget (k+1) (Nat.zero_le _)
    cases ran : drive machine (engine a o) p f q.budget (k+1)
        (point q.fid (machine.start r.code) [] 0) (beginState f x q.next (id::ids)) with
    | rejected why site count =>
      rw [ran] at reached
      refine ⟨reached.1,?_⟩
      rcases reached.2 with short|short
      · have upper : ticks r (o q.next) ≤ ticks r true := by
          cases o q.next <;> simp [ticks,selectedArm]
        refine .inr ⟨?_,short⟩
        cases limit with
        | true => rfl
        | false => exact ((Nat.not_le.mpr short) (Nat.le_trans upper (time rfl))).elim
      · exact .inl short
    | success out =>
      rw [ran] at reached
      obtain ⟨correct,value,memory,timing,count,all⟩ := reached
      refine ⟨correct,?_,value,timing,count,all,?_⟩
      · intro c mem
        simp [noPost] at mem
      rw [memory]
      cases o q.next
      · exact ⟨rfl,rfl,[],by simp [result,ended,beginState,blank,store,Store.ids,Full.empty,
          Full.Value.owners,Kind.owns]⟩
      · exact ⟨rfl,rfl,[id],by simp [result,ended,beginState,blank,store,Store.ids,Full.empty,
          Full.Value.owners,Kind.owns]⟩

#print axioms opening
#print axioms verified
end Makoto.S1.HostReserve.Shared.Alias
