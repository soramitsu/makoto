import HostHeapAliasTrace

/-! Read back the first two steps of an alias wrapper and all its
    clone receipts. A denied allocation has no clone steps. -/
namespace Makoto.S1.HostReserve.Shared.Alias
open Schema Raw Full Raw.Full.SharedHeap
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192


variable {p : Schema.Program} {f : Func} {a : Interface} {o : Heap.Oracle} {q : VC.Input}
    {b : Budget} {fuel fid n id : Nat} {ids : List Nat} {r : Body} {x : Full.Value}
    {out : Answer Window State Full.Value}

def Confirmed (p : Schema.Program) (f : Func) (a : Interface) (r : Body)
    (o : Heap.Oracle) (n : Nat) (x : Full.Value) (id : Nat) (ids : List Nat)
    (out : Answer Window State Full.Value) : Prop :=
  ∃ pending active cuts tail answer,
    out.history = pending::active::(cuts ++ tail) ∧ cuts.length = (selectedArm r (o n)).length ∧
    observed pending = some answer ∧
    Receipt p a r.callee o n (.sharedTryNew x) answer pending.data.next ∧
    active = entered f x n id ids (o n) ∧
    if o n then Steps p f a o ⟨id,x⟩ n ids [2] r.arm cuts else cuts = []

theorem checkedTrace (sel : Selected p f a r) (fit : fits p false 64 a.ty x = true)
    (live : x.live = true)
    (ran : drive machine (engine a o) p f b fuel (point fid (machine.start r.code) [] 0)
      (beginState f x n (id::ids)) = .success out) :
    Confirmed p f a r o n x id ids out := by
  have first : machine.fetch (machine.start r.code) =
      some (⟨request r.callee,r.init.1,r.init.2⟩,⟨r.code,1⟩) := rfl
  have alloc := draw (o := o) (n := n) (id := id) (ids := ids) sel fit live
  have planOk : plan p {} ⟨request r.callee,r.init.1,r.init.2⟩ = .next := by
    obtain ⟨g,fn,op⟩ := sel.target
    simp [plan,request,invoke,fn,Calls.opBody op]
  obtain ⟨m,later,next,head⟩ :=
    peelNext first alloc planOk (by simp [request]) (by simp [request]) ran
  have second : machine.fetch ⟨r.code,1⟩ =
      some (⟨switchOp r.arm,r.branch.1,r.branch.2⟩,⟨r.code,2⟩) := rfl
  let adv : Advice := {arm := if o n then 0 else 1}
  let dst := point fid (machine.start (selectedArm r (o n))) [.block ⟨r.code,2⟩] 2
  have jump : 1 < b.steps →
      step machine p b adv (point fid ⟨r.code,1⟩ [] 1) = ⟨.enter,.running,dst⟩ := by
    intro time
    rw [Static.fetched' (k := []) (c := point fid ⟨r.code,1⟩ [] 1) (b := b) rfl second time rfl]
    unfold adv dst
    cases o n <;> rfl
  obtain ⟨_,picked⟩ := branch (x := x) (n := n) (id := id) (ids := ids) (o := o) sel (o n)
  obtain ⟨k,rest,body,hist⟩ := peel second picked jump next
  let answer : Heap.Reply Full.Value := .allocated (if o n then some x else none)
  have actual : Heap.run o n (.sharedTryNew x) =
      some (answer,(optionAt f x n id ids (o n)).data.next) := by
    simp only [Heap.run,answer]
    cases o n <;> rfl
  have receipt : Receipt p a r.callee o n (.sharedTryNew x) answer
      (optionAt f x n id ids (o n)).data.next :=
    ⟨actual,SharedHeap.contract (op := .sharedTryNew x) sel.linked trivial actual⟩
  have seen : observed (optionAt f x n id ids (o n)) = some answer := by
    unfold answer
    cases o n <;> rfl
  refine ⟨optionAt f x n id ids (o n),entered f x n id ids (o n),?_⟩
  rw [head,hist]
  unfold dst at body
  cases bit : o n with
  | false =>
    rw [bit] at seen receipt
    exact ⟨[],rest.history,answer,rfl,rfl,seen,receipt,rfl,rfl⟩
  | true =>
    rw [bit] at seen receipt body
    obtain ⟨cuts,tail,history,len,effects⟩ := observedArm (cell := ⟨id,x⟩)
      (machine.init r.arm) fit sel.checked body
    exact ⟨cuts,tail,answer,by rw [history],len,seen,receipt,rfl,effects⟩

theorem receipts (ok : acceptsBody p f a = some r) (idx : p.fns[q.fid]? = some f)
    (good : Static.Admissible p f q.args) (depth : 0 < q.budget.depth)
    (time : ticks r (o q.next) ≤ q.budget.steps) (enough : frames r (o q.next) ≤ q.fuel) :
    ∃ x out id ids, q.args = [x] ∧ enter p a q o = .success out ∧
      (initial (store f x) q.next q.fuel).data.stock = id::ids ∧
      Confirmed p f a r o q.next x id ids out ∧
      out.memory = result f x q.next id ids (o q.next) ∧
      out.history.length = frames r (o q.next) ∧ ∀ cut ∈ out.history, Good cut := by
  have sel := selected ok
  obtain ⟨x,one,prep,fit,live,unique⟩ := prepared sel good
  let s := initial (store f x) q.next q.fuel
  have valid : Good s := fresh unique q.next q.fuel
  have len : s.data.stock.length = q.fuel := List.length_range'
  have pos : 0 < frames r (o q.next) := Nat.succ_pos _
  obtain ⟨id,ids,stock⟩ := List.exists_cons_of_ne_nil
    (List.ne_nil_of_length_pos (by omega : 0 < s.data.stock.length))
  have first : initial (store f x) q.next q.fuel = beginState f x q.next (id::ids) := by
    rw [← stock]
    rfl
  have init : Good (beginState f x q.next (id::ids)) := first ▸ valid
  have reached := execution (fid := q.fid) (o := o) sel fit live init q.budget q.fuel (Nat.zero_le _)
  cases ran : drive machine (engine a o) p f q.budget q.fuel
      (point q.fid (machine.start r.code) [] 0) (beginState f x q.next (id::ids)) with
  | rejected why site count =>
    rw [ran] at reached
    rcases reached.2 with short|short <;> omega
  | success out =>
    rw [ran] at reached
    obtain ⟨_,_,memory,_,count,all⟩ := reached
    refine ⟨x,out,id,ids,one,?_,stock,checkedTrace sel fit live ran,memory,count,all⟩
    simp only [enter,Nat.ne_of_gt depth,if_false,idx,opening sel idx,prep,first]
    exact ran

#print axioms checkedTrace
#print axioms receipts
end Makoto.S1.HostReserve.Shared.Alias
