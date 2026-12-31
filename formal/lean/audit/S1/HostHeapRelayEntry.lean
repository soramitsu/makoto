import HostHeapRelayDrive

/-! The decoded entry computes its depth threshold internally. Callers
    supply a structural check bound, not a trusted depth or time claim.
    A successful return has no active or suspended Shared handle. -/
namespace Makoto.S1.HostReserve.Shared.Relay
open Schema Raw Full Raw.Full.SharedHeap Alias
open Handoff (parked)
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

abbrev Result := Outcome Window Scope Full.Value Full.Fault

def enter (p : Schema.Program) (a : Interface) (limit : Nat) (q : VC.Input) (o : Heap.Oracle) : Result :=
  match p.fns[q.fid]?,Raw.beginAt machine p q.fid with
  | some f,some c =>
    match check p f a limit with
    | none => .rejected .invalid 0 0
    | some (_,_,h) =>
      if q.budget.depth < h+1 then .rejected .limit 0 0 else
      match Calls.prepare p f q.args with
      | some s => drive machine (engine a o) p f q.budget q.fuel c (home (initial s q.next q.fuel))
      | none => .rejected .invalid 0 0
  | _,_ => .rejected .invalid 0 0

def Safe (p : Schema.Program) (f : Func) (a : Interface) (limit count depth : Nat)
    (q : VC.Input) (o : Heap.Oracle) : Prop :=
  ∃ x c, q.args = [x] ∧ Raw.beginAt machine p q.fid = some c ∧
    Calls.prepare p f q.args = some (store f x) ∧
    let first := initial (store f x) q.next q.fuel
    match enter p a limit q o with
    | .rejected why .. => why = .limit ∧
      (q.budget.depth < depth+1 ∨ q.budget.steps < ticks count (o q.next) ∨ q.fuel < frames count (o q.next))
    | .success out =>
      Full.Correct machine (engine a o) p f q.budget c (home first) out ∧
      out.value = Full.unit ∧ out.state.ticks = ticks count (o q.next) ∧
      out.history.length = frames count (o q.next) ∧ (∀ s ∈ out.history, Good s.mem) ∧
      out.memory.chain = [] ∧ out.memory.mem.cells = [] ∧
      out.memory.mem.data.next = q.next+1 ∧
      ∃ used, first.data.stock = used ++ out.memory.mem.data.stock ∧
        used.length = (if o q.next then 1 else 0) ∧
        out.memory.mem.data.store.retired = used ++ x.owners

def verify (bytes : List UInt8) (a : Interface) (fid limit : Nat) :
    Option (Schema.Program × Func × Body × Nat × Nat) := do
  let p ← decodeAll bytes
  guard (Bridge.declarations p && GateRaw.Drive.bodyless p)
  let f ← p.fns[fid]?
  let r ← check p f a limit
  return (p,f,r)

variable {p : Schema.Program} {f : Func} {a : Interface} {r : Body} {q : VC.Input}
    {limit count depth fid : Nat} {bytes : List UInt8}

theorem opening (sel : Header p f a r limit count depth) (idx : p.fns[q.fid]? = some f) :
    Raw.beginAt machine p q.fid = some (point q.fid (machine.start r.code) [] 0) := by
  simp only [Raw.beginAt,idx,sel.fn,Option.bind_eq_bind,Option.bind_some]
  rfl

theorem verified (ok : check p f a limit = some (r,count,depth)) (idx : p.fns[q.fid]? = some f)
    (args : Static.Admissible p f q.args) (o : Heap.Oracle) : Safe p f a limit count depth q o := by
  have sel := selected ok
  obtain ⟨x,one,prep,fit,live,nodup⟩ := prepared sel args
  have pc := opening sel idx
  refine ⟨x,_,one,pc,prep,?_⟩
  by_cases short : q.budget.depth < depth+1
  · simp [enter,idx,pc,ok,short]
  simp only [enter,short,if_false,idx,pc,prep,ok]
  cases fuel : q.fuel with
  | zero => exact ⟨rfl,.inr (.inr (Nat.succ_pos _))⟩
  | succ k =>
    let s := initial (store f x) q.next (k+1)
    obtain ⟨id,ids,stock⟩ := List.exists_cons_of_ne_nil
      (List.ne_nil_of_length_pos (by
        change 0 < (List.range' _ (k+1)).length
        simp : 0 < s.data.stock.length))
    have startEq : s = beginState f x q.next (id::ids) := by
      rw [← stock]
      rfl
    have valid : Good s := Alias.fresh nodup q.next (k+1)
    rw [startEq] at valid
    rw [show initial (store f x) q.next (k+1) = _ from startEq]
    have reached := execution (fid := q.fid) (o := o) sel fit live valid q.budget (k+1)
      (Nat.le_of_not_gt short) (Nat.zero_le _)
    cases ran : drive machine (engine a o) p f q.budget (k+1)
        (point q.fid (machine.start r.code) [] 0) (home (beginState f x q.next (id::ids))) with
    | rejected why site count =>
      rw [ran] at reached
      exact ⟨reached.1,.inr reached.2⟩
    | success out =>
      rw [ran] at reached
      obtain ⟨correct,value,memory,timing,count,all⟩ := reached
      refine ⟨correct,value,timing,count,all,?_⟩
      rw [memory]
      cases o q.next
      · exact ⟨rfl,rfl,rfl,[],rfl,rfl,rfl⟩
      · exact ⟨rfl,rfl,rfl,[id],rfl,rfl,rfl⟩

theorem fromBytes (ok : verify bytes a fid limit = some (p,f,r,count,depth)) :
    (∀ u, Raw.Represents bytes u ↔ u = p) ∧ p.fns[fid]? = some f ∧
    ∀ q : VC.Input, q.fid = fid → Static.Admissible p f q.args →
      ∀ o, Safe p f a limit count depth q o := by
  simp only [verify,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq,Prod.exists] at ok
  obtain ⟨_,read,_,_,_,idx,_,_,_,checked,rfl,rfl,rfl,rfl,rfl⟩ := ok
  refine ⟨Raw.uniqueAt read,idx,?_⟩
  intro q same good o
  exact verified checked (same.symm ▸ idx) good o

/-- Explicit entry progress at the computed bound. Every history cut
    has the same complete inventory, even during a handoff. -/
theorem success (ok : verify bytes a q.fid limit = some (p,f,r,count,depth))
    (good : Static.Admissible p f q.args) (o : Heap.Oracle)
    (room : depth+1 ≤ q.budget.depth) (time : ticks count (o q.next) ≤ q.budget.steps)
    (fuel : frames count (o q.next) ≤ q.fuel) :
    ∃ x out used, q.args = [x] ∧ enter p a limit q o = .success out ∧
      out.value = Full.unit ∧ out.memory.chain = [] ∧ out.memory.mem.cells = [] ∧
      out.memory.mem.data.next = q.next+1 ∧
      (initial (store f x) q.next q.fuel).data.stock = used ++ out.memory.mem.data.stock ∧
      used.length = (if o q.next then 1 else 0) ∧
      out.memory.mem.data.store.retired = used ++ x.owners ∧
      ∀ s ∈ out.history, Good s.mem ∧
        s.mem.books.Perm (x.owners ++ (initial (store f x) q.next q.fuel).data.stock) := by
  obtain ⟨x,c,one,_,_,result⟩ := (fromBytes ok).2.2 q rfl good o
  cases ran : enter p a limit q o with
  | rejected why site t =>
    rw [ran] at result
    rcases result.2 with short|short|short <;> omega
  | success out =>
    rw [ran] at result
    obtain ⟨⟨_,_,_,final,cuts,history,valid⟩,value,_,_,all,child,cells,next,used,stock,len,paid⟩ := result
    refine ⟨x,out,used,one,rfl,value,child,cells,next,stock,len,paid,?_⟩
    intro s mem
    refine ⟨all s mem,?_⟩
    let first := initial (store f x) q.next q.fuel
    have full : (engine a o).books (home first) = x.owners ++ first.data.stock := by
      rw [books]
      change (store f x).inventory ++ [] ++ first.data.stock = _
      rw [Alias.inventory,List.append_nil]
    rw [← full,← books (a := a) (o := o)]
    rw [history,List.mem_append,List.mem_singleton] at mem
    rcases mem with hit|rfl
    · exact (valid s hit).2.1
    · have empty : (engine a o).held out.value = [] := by
        simp [value,engine,Full.unit,Value.owners,Kind.owns]
      simpa only [empty,List.nil_append] using final.2.2.1

#print axioms success
#print axioms opening
#print axioms verified
#print axioms fromBytes
end Makoto.S1.HostReserve.Shared.Relay
