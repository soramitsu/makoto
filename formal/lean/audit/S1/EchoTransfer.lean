import EchoDetach
import EchoFixedBytes
import EchoSpawnStart
import EchoAllocationSwitch

/-! A sequence of visits to Echo's launch window. Each visit supplies
    a socket and a scheduler response. Ordinary scalar work between
    visits is projected out. The parent retains the two cells, drops
    both at cleanup and never keeps a newly issued worker permission. -/
namespace Makoto.S1.EchoTransfer
open HostSpawn EchoSpawn HostLive SharedCells Tasks EchoDetach
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

structure Visit where
  socket : Int
  result : Option TaskId

def check (p : Schema.Program) :=
  EchoShared.check p && EchoClosure.check p && EchoDetach.check p

def next (q : Snapshot) (sock : Int) : Snapshot :=
  {q with slots := setSlot q.slots 27 (some (Value.num .i64 sock))}

def restored (q : Snapshot) (v : Visit) :=
  let input := next q v.socket
  if v.result.isSome then input else failure input

def Ready (p : Schema.Program) (q : Snapshot) (a : Args) :=
  prepare p q a.counterTag = some a ∧ Free q

def Valid (q : Snapshot) (v : Visit) :=
  Ty.i64.Fits v.socket ∧ ∀ j, v.result = some j → FreshId q j

def distinct (q : Snapshot) (answer : Option TaskId) :=
  q.grants.workers.all fun w => some w.1 != answer

theorem noCollision {q : Snapshot} {v : Visit} (valid : Valid q v) : distinct q v.result = true := by
  apply List.all_eq_true.mpr
  intro w mem
  exact bne_iff_ne.mpr fun eq => valid.2 w.1 eq.symm w.2 (.inr ⟨w,mem,rfl⟩)

def launch (p : Schema.Program) (o : Heap.Oracle) (n tag : Nat) (q : Snapshot) (v : Visit) :
    Option (Snapshot × Option Snapshot) := do
  if !distinct q v.result then none else do
    let parent := next q v.socket
    let a ← prepare p parent tag
    let (_,_,slots) ← EchoShared.cloneArgs parent.slots o n
    let req := request {parent with slots} a
    let (got,out) ← EchoDetach.run p (reply parent req v.result)
    guard (got = v.result)
    return (out,v.result.map fun _ => worker req)

def endSlots (s : Frame) : Option Frame := do
  let t ← dropPlace s ⟨17,[]⟩
  dropPlace t ⟨12,[]⟩

variable {p : Schema.Program} {q : Snapshot} {a : Args} {v : Visit} {vs : List Visit}
  {o : Heap.Oracle} {n : Nat}

theorem keep (ready : Ready p q a) (valid : Valid q v) :
    Ready p (next q v.socket) {a with socket := v.socket} ∧
    Ready p (restored q v) {a with socket := v.socket} ∧
    (restored q v).grants = q.grants := by
  obtain ⟨accepted,free⟩ := ready
  obtain ⟨code,state,_,ids,bounds,ok⟩ := EchoSpawn.checked.mp accepted
  have moved (t : Snapshot) (agree : t.grants = q.grants)
      (equal : ∀ i, i ≠ 27 → i ≠ 38 → t.slots i = q.slots i)
      (socket : t.slots 27 = some (Value.num .i64 v.socket))
      (err : t.slots 38 = none ∨ t.slots 38 = some (.record 3 [])) :
      Ready p t {a with socket := v.socket} := by
    obtain ⟨⟨one,two⟩,⟨b,c,d,e⟩,_,limit⟩ := state
    have grant : HostSpawn.accepts t (request t {a with socket := v.socket}) = true := by
      simp only [HostSpawn.accepts,EchoSpawn.request,agree,equal 35 (by decide) (by decide)]
      exact ok
    refine ⟨EchoSpawn.checked.mpr ⟨code,⟨⟨?_,?_⟩,⟨?_,?_,?_,?_⟩,socket,?_⟩,rfl,ids,
      ⟨valid.1,bounds.2⟩,grant⟩,?_,?_,?_,?_,err⟩
    all_goals
      rw [equal _ (by decide) (by decide)]
      first | assumption | exact one | exact two | exact limit | exact free.1 |
        exact free.2.1 | exact free.2.2.1 | exact free.2.2.2.1
  have start : Ready p (next q v.socket) {a with socket := v.socket} :=
    moved _ rfl (fun _ h _ => if_neg h) rfl free.2.2.2.2
  refine ⟨start,?_⟩
  unfold restored
  split
  · exact ⟨start,rfl⟩
  · exact ⟨moved _ rfl (fun _ h k => (if_neg k).trans (if_neg h)) rfl (.inr rfl),rfl⟩

def projects (a : Args) (v : Visit) : Option Snapshot :=
  v.result.map fun _ => ⟨EchoShared.child a.mu a.count v.socket a.limit,{cells := [a.mu,a.count]}⟩

theorem one (ok : check p = true) (ready : Ready p q a) (valid : Valid q v) :
    launch p o n a.counterTag q v = some (restored q v,projects a v) := by
  obtain ⟨start,_⟩ := keep ready valid
  have copy := (EchoSpawn.window start.1 o n).2.2.1
  let t := next q v.socket
  let b := {a with socket := v.socket}
  change EchoShared.cloneArgs (next q v.socket).slots o n = some (n,_,(next q v.socket).slots) at copy
  have route := routed (Bool.and_eq_true_iff.mp ok).2 start.2 b v.result valid.2
  simp only [launch,noCollision valid,Bool.not_true,Bool.false_eq_true,if_false,start.1,copy,Option.bind_eq_bind,Option.bind_some]
  change (EchoDetach.run p (reply t (EchoSpawn.request t b) v.result)).bind _ = _
  rw [route]
  simp only [Option.bind_some,guard,if_true]
  rfl

def repeatVisits (p : Schema.Program) (o : Heap.Oracle) (n tag : Nat) (q : Snapshot) :
    List Visit → Option (Snapshot × List Snapshot)
  | [] => some (q,[])
  | v::vs => do
    let (t,child) ← launch p o n tag q v
    let (u,rest) ← repeatVisits p o n tag t vs
    return (u,child.toList ++ rest)

theorem visits (ok : check p = true) (ready : Ready p q a)
    (correct : ∀ v ∈ vs, Valid q v) (o : Heap.Oracle) (n : Nat) :
    ∃ t z, repeatVisits p o n a.counterTag q vs = some (t,vs.filterMap (projects a)) ∧
      Ready p t {a with socket := z} ∧ t.grants = q.grants ∧
      ∀ i, i ≠ 27 → i ≠ 38 → t.slots i = q.slots i := by
  induction vs generalizing q a with
  | nil => exact ⟨q,a.socket,rfl,ready,rfl,fun _ _ _ => rfl⟩
  | cons v vs ih =>
    have valid := correct v (by simp)
    obtain ⟨_,again,grants⟩ := keep ready valid
    have rest : ∀ x ∈ vs, Valid (restored q v) x := by
      intro x mem
      have allowed := correct x (by simp [mem])
      simpa only [Valid,FreshId,permits,grants] using allowed
    obtain ⟨t,z,run,last,rights,same⟩ := ih again rest
    refine ⟨t,z,?_,last,rights.trans grants,?_⟩
    · rw [repeatVisits,one ok ready valid,Option.bind_eq_bind,Option.bind_some]
      change (repeatVisits p o n _ (restored q v) vs).bind _ = _
      rw [run,Option.bind_some,List.filterMap_cons]
      cases h : projects a v <;> rfl
    · intro i socket stale
      rw [same i socket stale]
      unfold restored
      split <;> simp [next,EchoDetach.failure,setSlot,stale,socket]

theorem cleanup (ready : Ready p q a) :
    endSlots q.slots = some (setSlot (setSlot q.slots 17 none) 12 none) := by
  obtain ⟨_,⟨⟨m,h⟩,_⟩,_⟩ := EchoSpawn.checked.mp ready.1
  have last : setSlot q.slots 17 none 12 = some (wrapped a.mu) := m
  simp only [endSlots,dropped h,Option.bind_eq_bind,Option.bind_some,dropped last]

def serves (p : Schema.Program) (a : Args) (s : Snapshot) :=
  ∃ g body xs socket, p.fns[7]? = some g ∧ g.body = some body ∧
    (∃ f x y, p.fns[14]? = some f ∧ f.body = some (EchoClosure.callBody xs x y)) ∧
    s.grants = ⟨[a.mu,a.count],[]⟩ ∧
    Closure.relay s.slots xs = some (EchoShared.child a.mu a.count socket a.limit,
      EchoClosure.residue socket a.limit) ∧
    ∀ dropped, FixedSlots.Drops p g [.block (Raw.machine.start body)] dropped →
      dropped.Nodup ∧ ∀ i, i ∈ dropped ↔ i ∈ [1,2]

theorem service (ok : check p = true) (s : Snapshot) (mem : s ∈ vs.filterMap (projects a)) :
    serves p a s := by
  obtain ⟨v,_,result⟩ := List.mem_filterMap.mp mem
  obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp result
  have code := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2
  obtain ⟨f,g,args,x,y,body,src,dst,call,decl,relay,_,_,active,_⟩ :=
    EchoClosure.start (m := a.mu) (a := a.count) code rfl rfl v.socket a.limit ⟨1,2⟩
      (by decide) (by decide)
  refine ⟨g,body,args,v.socket,dst,decl,⟨f,x,y,src,call⟩,rfl,relay,?_⟩
  intro dropped path
  obtain ⟨nodup,all⟩ := FixedSlots.accounted active path
  exact ⟨nodup,fun i => (all i).trans (EchoClosure.supplied a.mu a.count i)⟩

theorem fromBytes {bs : List UInt8} (read : Raw.decodeAll bs = some p) (ok : check p = true)
    (ready : Ready p q a) (correct : ∀ v ∈ vs, Valid q v) (o : Heap.Oracle) (n : Nat) :
    (∀ r, Raw.Represents bs r ↔ r = p) ∧
    ∃ t children, repeatVisits p o n a.counterTag q vs = some (t,children) ∧
      children = vs.filterMap (projects a) ∧ (∀ s ∈ children, serves p a s) ∧
      t.grants = q.grants ∧ (∀ i, i ≠ 27 → i ≠ 38 → t.slots i = q.slots i) ∧
      endSlots t.slots = some (setSlot (setSlot t.slots 17 none) 12 none) := by
  obtain ⟨t,z,run,last,rights,same⟩ := visits ok ready correct o n
  exact ⟨Raw.uniqueAt read,t,_,run,rfl,service ok,rights,same,cleanup last⟩

#print axioms keep
#print axioms visits
#print axioms service
#print axioms fromBytes
/-- Supply the scalar loop inputs after the two allocations. Their
    computation and the cell constructors are separate from this rule. -/
def enter (s : Frame) (a : Args) (workers : List (TaskId × Tag)) : Snapshot :=
  ⟨setSlot (setSlot s 21 (some (Value.num .u64 a.limit))) 27 (some (Value.num .i64 a.socket)),
    ⟨[a.mu,a.count],workers⟩⟩

def room (s : Frame) := ∀ i, 31 ≤ i → i ≤ 39 → s i = none

variable {s : Frame}

theorem initial (ok : check p = true) (space : room s)
    (ids : 0 < a.mutexId ∧ 0 < a.counterId ∧ a.mutexId ≠ a.counterId)
    (bounds : Ty.i64.Fits a.socket ∧ Ty.u64.Fits a.limit) (workers : List (TaskId × Tag)) :
    Ready p (enter (EchoShared.install s a.mu a.count) a workers) a := by
  let t := enter (EchoShared.install s a.mu a.count) a workers
  have empty : ∀ i, 31 ≤ i → i ≤ 39 → t.slots i = none := by
    intro i lo hi
    simp [t,enter,EchoShared.install,setSlot,show i ≠ 27 by omega,show i ≠ 21 by omega,
      show i ≠ 17 by omega,show i ≠ 12 by omega,space i lo hi]
  have accepted : HostSpawn.accepts t (EchoSpawn.request t a) = true :=
    HostSpawn.accepted.mpr ⟨empty 35 (by decide) (by decide),fun _ member => member⟩
  have calls := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
  refine ⟨EchoSpawn.checked.mpr ⟨calls,⟨⟨rfl,rfl⟩,⟨?_,?_,?_,?_⟩,rfl,rfl⟩,rfl,ids,bounds,accepted⟩,
    ?_,?_,?_,?_,.inl ?_⟩
  all_goals exact empty _ (by decide) (by decide)

theorem setup (ok : check p = true) (vacant : EchoShared.Allocation.Vacant s) (space : room s)
    (ids : 0 < a.mutexId ∧ 0 < a.counterId ∧ a.mutexId ≠ a.counterId)
    (bounds : Ty.i64.Fits a.socket ∧ Ty.u64.Fits a.limit)
    (workers : List (TaskId × Tag)) (o : Heap.Oracle) (n : Nat) :
    let source := setSlot s 7 (some EchoShared.Allocation.zeroStats)
    let start := EchoShared.Allocation.replay o n source a.mu a.count
    (start = some (n+1,some 2,s) ∧ o n = false) ∨
    (start = some (n+2,some 2,s) ∧ o n = true ∧ o (n+1) = false) ∨
    ∃ t, start = some (n+2,none,t) ∧ o n = true ∧ o (n+1) = true ∧
      Ready p (enter t a workers) a := by
  dsimp only
  rw [EchoShared.Allocation.agrees vacant,
      EchoShared.setupValues _ _ _ _ (vacant 12 (by decide) (by decide))
        (vacant 17 (by decide) (by decide))]
  unfold EchoShared.result
  cases first : o n with
  | false => exact .inl ⟨rfl,rfl⟩
  | true =>
    cases second : o (n+1) with
    | false => exact .inr (.inl ⟨rfl,rfl,rfl⟩)
    | true => exact .inr (.inr ⟨_,rfl,rfl,rfl,initial ok space ids bounds workers⟩)

#print axioms initial
#print axioms setup
end Makoto.S1.EchoTransfer
