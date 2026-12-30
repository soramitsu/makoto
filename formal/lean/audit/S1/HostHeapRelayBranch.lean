import HostHeapRelayHeader

/-! On refusal no nested call is entered. On success the populated
    arm starts with one live handle for the freshly allocated cell. -/
namespace Makoto.S1.HostReserve.Shared.Relay
open Schema Raw Full Raw.Full.SharedHeap Alias
open Handoff (parked)
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {a : Interface} {o : Heap.Oracle}
    {r : Body} {x : Full.Value} {ids : List Nat}
    {fuel count depth n id fid site : Nat} {loc : Span} {z : Window}

def charged (count : Nat) (grant : Bool) := if grant then count else 0

theorem draw (sel : Header p f a r fuel count depth) (fit : fits p false 64 a.ty x = true)
    (live : x.live = true) :
    effect p f a o (beginState f x n (id::ids)) (request r.callee) =
      some (optionAt f x n id ids (o n)) := by
  have size := sel.space
  have read : readOperand (store f x) (.Move 0) = some (x,blank f) := by
    have filled : List.replicate f.locals.length Full.empty =
        Full.empty :: List.replicate (f.locals.length-1) Full.empty := by
      conv => lhs; rw [show f.locals.length = f.locals.length-1+1 by omega]
      exact List.replicate_succ ..
    simp [store,readOperand,load,locate,resolve,Full.get,live,Store.replace,guard,blank,filled]
  have slot : SharedHeap.free (beginState f x n (id::ids)) 1 = true := by
    simp [SharedHeap.free,beginState,State.roots,store,
      show 0 < f.locals.length-1 by omega,Full.empty,Value.kind,Value.children]
  have apart : away (beginState f x n (id::ids)) 1 (.Move 0) = true := rfl
  have before : readOperand (beginState f x n (id::ids)).data.store (.Move 0) =
      some (x,blank f) := read
  simp only [effect,request,sel.linked,sel.alloc,sel.option,before,allocate,slot,apart]
  cases h : o n <;> simp [beginState,optionAt,h,fit,Heap.run,drawn,denied,guard]

theorem branch (sel : Header p f a r fuel count depth) (grant : Bool) :
    SharedHeap.choose f a (optionAt f x n id ids grant) (switchOp r.arm) =
      some (entered f x n id ids grant,selectedArm r grant) ∧
    perform a o p f (home (optionAt f x n id ids grant)) (switchOp r.arm) =
      .ok {data := home (entered f x n id ids grant),advice := {arm := if grant then 0 else 1}} := by
  have two : 2 < f.locals.length := sel.space
  have pick : SharedHeap.choose f a (optionAt f x n id ids grant) (switchOp r.arm) =
      some (entered f x n id ids grant,selectedArm r grant) := by
    cases grant <;>
      simp [SharedHeap.choose,optionAt,drawn,denied,beginState,Alias.entered,Alias.ended,switchOp,sel.option,
        sel.handle,SharedHeap.pick,Entry.roots,guard,expose,SharedHeap.free,State.roots,
        blank,two,Value.kind,Value.children,handles,drop,remove,retire,SharedHeap.rest,
        Entry.ids,selectedArm]
  refine ⟨pick,?_⟩
  change pack [] (Alias.perform a o p f (optionAt f x n id ids grant) (switchOp r.arm)) = _
  unfold Alias.perform
  rw [pick]
  cases grant <;> rfl

theorem resume (sel : Header p f a r fuel count depth) (fit : fits p false 64 a.ty x = true)
    (tail : machine.rest z = [⟨.Return none,site,loc⟩])
    (grant : Bool) (valid : Good (entered f x n id ids grant)) :
    Run (depth+1) p f a o (point fid (machine.start (selectedArm r grant)) [.block z] 2)
      (home (entered f x n id ids grant)) (home (result f x n id ids grant))
      (2 + charged count grant + 1) (charged count grant + 2) := by
  cases grant with
  | false =>
    obtain ⟨_,found,_⟩ := StaticBox.Series.head tail
    exact pop (machine.init []) valid rfl (Nat.le_succ _) (leave found tail sel.ret valid rfl rfl)
  | true =>
    exact arm (cell := ⟨id,x⟩) (machine.init r.arm) tail sel.ret fit sel.checked valid

#print axioms draw
#print axioms branch
#print axioms resume
end Makoto.S1.HostReserve.Shared.Relay
