import HostProjectedCheck

/-! The checked type and the live bounds tickets determine the
    path and all values consumed before the allocation decision. -/
namespace Makoto.S1.HostReserve.Projected
open Schema Raw Full HostLive
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {st mid u : Static.St} {s h t : Store}
    {k : StmtKind} {dst i fresh : Nat} {q : Schema.Place} {o : Schema.Operand}

structure Input where
  container : Full.Value
  path : List Nat
  old : Option Nat
  vector : Heap.Vec Full.Value
  n : Nat

def Input.site (x : Input) (r : Plan) : Site :=
  ⟨r.target.localId,r.dst,x.old,x.vector,x.n,r.width,r.elem⟩

def Input.before (x : Input) : Full.Value :=
  .node (.vec x.old x.vector.cap) x.vector.elems

def Input.after (x : Input) (r : Plan) (d : Decision) (fresh : Nat) : Full.Value :=
  (x.site r).value (name (x.site r) d fresh) d.cap

def inspect (p : Schema.Program) (f : Func) (s : Store) (r : Plan) : Option Input := do
  let (root,path,.node (.vec old cap) xs) ← locate s r.target | none
  guard (old.isSome = decide (0 < cap) ∧ xs.length ≤ cap ∧ cap ≤ Heap.usizeMax)
  let .scalar .Usize z ← readArg p f s (.Value r.count) | none
  return ⟨root,path,old,⟨xs,cap⟩,z.toNat⟩

structure Ready (p : Schema.Program) (s : Store) (r : Plan) (x : Input) : Prop where
  found : locate s r.target = some (x.container,x.path,x.before)
  fits : Static.Has p false (.Vec r.elem) x.before
  scalar : readOperand s r.count = some (number x.n .Usize,s)
  old : x.old.isSome = decide (0 < x.vector.cap)
  labels : ∀ v ∈ x.vector.elems, v.every StaticVec.label = true
  pre : Heap.Pre (x.site r).request

variable {r : Plan} {x : Input}

theorem Rule.inspect (rule : Rule p f st k r u) (model : Static.Models p f st s)
    (valid : s.every StaticVec.label = true) :
    ∃ x, Projected.inspect p f s r = some x ∧ Ready p s r x := by
  obtain ⟨v,_,pi,a,_,_,_,found,_,typed,_⟩ :=
    Static.complete' model rule.place rule.ready
  obtain ⟨old,cap,xs,rfl,len,all⟩ := Calls.vecOf typed
  obtain ⟨named,children⟩ := StaticVec.vectorAt valid found
  obtain ⟨z,read⟩ := RandomReady.extent model rule.scalar
  obtain ⟨range,_,id,operand,_⟩ := readScalar read
  cases id
  simp [Raw.Data.inRange,Raw.Data.signed,Raw.Data.bits] at range
  have nonnegative : 0 ≤ z := by omega
  have upper : cap ≤ Heap.usizeMax := by unfold Heap.usizeMax; omega
  have small : z.toNat ≤ Heap.usizeMax := by unfold Heap.usizeMax; omega
  refine ⟨⟨v,pi,old,⟨xs,cap⟩,z.toNat⟩,?_,found,typed,?_,named,children,⟨len.1,upper⟩,small⟩
  · simp [Projected.inspect,found,named,len.1,upper,read,guard]
  · simpa [Int.toNat_of_nonneg nonnegative] using operand

theorem Ready.reply (ready : Ready p s r x) (o : Heap.Oracle) (next : Nat) :
    let a := x.site r
    let d := choose a (o next)
    Heap.run o next a.request = some (HostReserve.reply a d,next + d.asked.toNat) ∧
      Heap.Post a.request (HostReserve.reply a d) ∧
      d.asked.toNat = Heap.draws a.request := by
  obtain ⟨_,_,run,post,count⟩ := Heap.run_spec ready.pre o next
  rw [agrees] at run
  cases run
  exact ⟨agrees _ _ _,post,Nat.add_left_cancel count⟩

theorem Ready.updated (ready : Ready p s r x) (yes : Bool) (fresh : Nat) :
    let a := x.site r
    let d := choose a yes
    Static.Has p false (.Vec r.elem) (x.after r d fresh) ∧
      (x.after r d fresh).every StaticVec.label = true := by
  let d := choose (x.site r) yes
  have post : Heap.Post (x.site r).request (HostReserve.reply (x.site r) d) :=
    (ready.reply (fun _ => yes) 0).2.1
  have size : x.vector.elems.length ≤ d.cap ∧ d.cap ≤ Heap.usizeMax := post.1
  have small : d.cap < 2^64 := by unfold Heap.usizeMax at size; omega
  have before := ready.fits
  unfold Input.before at before
  cases before with
  | vec _ all =>
    refine ⟨.vec ⟨size.1,small⟩ all,?_⟩
    have keep : (name (x.site r) d fresh).isSome = decide (0 < d.cap) := by
      obtain ⟨_,_,more,same⟩ := policy (x.site r) yes
      cases grew : d.grew with
      | false =>
        have cap : d.cap = x.vector.cap := same grew
        simp [name,grew,cap,Input.site,ready.old]
      | true =>
        have pos : 0 < d.cap := Nat.lt_of_le_of_lt (Nat.zero_le _) (more grew)
        simp [name,grew,pos]
    change (Full.Value.node (.vec (name (x.site r) d fresh) d.cap)
      x.vector.elems).every StaticVec.label = true
    simp only [Full.Value.every,StaticVec.label,keep,beq_self_eq_true,Bool.true_and]
    simpa using ready.labels

#print axioms Rule.inspect
#print axioms Ready.reply
#print axioms Ready.updated
end Makoto.S1.HostReserve.Projected
