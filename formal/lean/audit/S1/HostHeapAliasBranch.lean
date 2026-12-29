import HostHeapAliasCheck

/-! Execute the entire sequence of aliases using the active cell's
    actual slot set. Refusal enters the empty arm and has no cell.
    In either case the return is the next instruction in the caller. -/
namespace Makoto.S1.HostReserve.Shared.Alias
open Schema Raw Full Raw.Full.SharedHeap
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {a : Interface} {o : Heap.Oracle}
    {r : Body} {x : Full.Value} {code : Block} {ids slots : List Nat}
    {n id tick fid site : Nat} {loc : Span} {w z : Window} {cell : Cell}

theorem arm (pos : machine.rest w = code)
    (tail : machine.rest z = [⟨.Return none,site,loc⟩])
    (ret : f.ret = .Unit) (fit : fits p false 64 a.ty cell.value = true)
    (ok : scan p f a slots code = true) (valid : Good (handles f cell n ids slots)) :
    Run p f a o (point fid w [.block z] tick) (handles f cell n ids slots)
      (ended f cell.ids n ids) (tick + code.length + 1) (code.length + 2) := by
  induction code generalizing w slots tick with
  | nil =>
    simp only [scan,List.isEmpty_iff] at ok
    subst slots
    obtain ⟨_,found,_⟩ := StaticBox.Series.head tail
    exact pop pos valid rfl (Nat.le_succ _) (leave found tail ret valid rfl rfl)
  | cons stmt rest ih =>
    obtain ⟨op,site,sp⟩ := stmt
    simp only [scan,Option.any_eq_true] at ok
    obtain ⟨out,checked,more⟩ := ok
    obtain ⟨next,found,after⟩ := StaticBox.Series.head pos
    obtain ⟨eff,plain,_,noBranch,noReturn,paid⟩ :=
      progress (n := n) (ids := ids) checked fit o site sp
    have run := ih (tick := tick+1) after more (effectKept valid eff).1
    rw [List.length_cons,show tick + (rest.length+1) = tick+1+rest.length by omega]
    exact ordinary pos found valid eff view.2.2.2.2 paid plain noBranch noReturn (by omega) run

def selectedArm (r : Body) (grant : Bool) := if grant then r.arm else []
def optionAt (f : Func) (x : Full.Value) (n id : Nat) (ids : List Nat) (grant : Bool) :=
  let s := beginState f x n (id::ids)
  if grant then drawn s 1 x (blank f) id ids else denied s 1 x (blank f)

def entered (f : Func) (x : Full.Value) (n id : Nat) (ids : List Nat) (grant : Bool) :=
  if grant then handles f ⟨id,x⟩ n ids [2] else ended f x.owners n (id::ids)

def result (f : Func) (x : Full.Value) (n id : Nat) (ids : List Nat) (grant : Bool) :=
  if grant then ended f (id::x.owners) n ids else ended f x.owners n (id::ids)

theorem draw (sel : Selected p f a r) (fit : fits p false 64 a.ty x = true)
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

theorem branch (sel : Selected p f a r) (grant : Bool) :
    SharedHeap.choose f a (optionAt f x n id ids grant) (switchOp r.arm) =
      some (entered f x n id ids grant,selectedArm r grant) ∧
    perform a o p f (optionAt f x n id ids grant) (switchOp r.arm) =
      .ok {data := entered f x n id ids grant,advice := {arm := if grant then 0 else 1}} := by
  have two : 2 < f.locals.length := sel.space
  have pick : SharedHeap.choose f a (optionAt f x n id ids grant) (switchOp r.arm) =
      some (entered f x n id ids grant,selectedArm r grant) := by
    cases grant <;>
      simp [SharedHeap.choose,optionAt,drawn,denied,beginState,entered,ended,switchOp,sel.option,
        sel.handle,SharedHeap.pick,Entry.roots,guard,expose,SharedHeap.free,State.roots,
        blank,two,Value.kind,Value.children,handles,drop,remove,retire,SharedHeap.rest,
        Entry.ids,selectedArm]
  refine ⟨pick,?_⟩
  unfold perform
  rw [pick]
  cases grant <;> rfl

theorem resume (sel : Selected p f a r) (fit : fits p false 64 a.ty x = true)
    (tail : machine.rest z = [⟨.Return none,site,loc⟩])
    (grant : Bool) (valid : Good (entered f x n id ids grant)) :
    Run p f a o (point fid (machine.start (selectedArm r grant)) [.block z] 2)
      (entered f x n id ids grant) (result f x n id ids grant)
      (2 + (selectedArm r grant).length + 1) ((selectedArm r grant).length + 2) := by
  cases grant with
  | false =>
    obtain ⟨_,found,_⟩ := StaticBox.Series.head tail
    exact pop (machine.init []) valid rfl (Nat.le_succ _) (leave found tail sel.ret valid rfl rfl)
  | true =>
    exact arm (cell := ⟨id,x⟩) (machine.init r.arm) tail sel.ret fit sel.checked valid

#print axioms arm
#print axioms draw
#print axioms branch
#print axioms resume

end Makoto.S1.HostReserve.Shared.Alias
