import HostTaskPair
import HostDepthGate

/-! Two independent Gate executions with separate worlds. Recover
    the nonzero draw and zero entry return even when the called Core
    has an empty ensures list. -/
namespace Makoto.S1.HostReserve.VC.Scheduled.Gate
open Schema Raw.Full HostLive GateRaw
open Machine.VC.Depth
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000

variable {p : Schema.Program} {f h : Func} {obs : Obs} {draw main : Control}
  {i depth : Nat} {store : Store} {bs : List UInt8}

structure Limits where
  budget : Raw.Budget
  fuel : Nat
  next : Nat
  world : Effects.World
  input : Calls.Oracle := Calls.noInput

def job (a : Limits) (i : Nat) : Input := ⟨i,[],a.budget,a.fuel,a.next,a.world,a.input⟩

def result (obs : Obs) (a : Limits) (i : Nat) (w : Effects.World) (v : Raw.Full.Value) :=
  ∃ rs x last, GateLoop.admitted obs GateLive.inputs GateLoop.initial rs ∧
    GateLoop.run GateLive.inputs GateLoop.initial rs = .returned x last [] ∧
    GateLoop.Progress obs GateLive.inputs GateLoop.initial rs (.returned x last []) ∧
    1 ≤ x ∧ x ≤ 255 ∧ w = GateLive.charge a.world rs.length ∧
    v = number (if i = 5 then x else 0) .U8

def accepts (obs : Obs) (a : Limits) (i : Nat) : Answer → Prop
  | .limit => True
  | .returned _ s v => result obs a i s.world v ∧ s.next = a.next ∧ s.stock = []

def GoalAt (obs : Obs) (a : Limits) (i : Nat) : Machine.VC.Contract :=
  fun _ _ _ _ w v => result obs a i w v

variable {a : Limits}

def reference (p : Schema.Program) (obs : Obs) (a : Limits) (i : Nat)
    (f : Func) (c : Control) (store : Store) (depth : Nat) :=
  let b : Raw.Budget := ⟨a.budget.steps,depth⟩
  Machine.VC.all Raw.machine p f obs b true (GoalAt obs a i p f)
    a.fuel c (Calls.boot f i store b) a.world

theorem extend {c : Control} (extra : Bundle.Depth.checks p = true)
    (at' : p.fns[i]? = some f) (start : Raw.beginAt Raw.machine p i = some c)
    (prepared : Calls.prepare p f [] = some store)
    (base : Bundle.Depth.bound i = depth-1) (positive : 0 < depth) (pos : 0 < a.budget.depth)
    (ref : reference p obs a i f c store depth) :
    Pair.certified p obs (job a i) (accepts obs a i) := by
  simp only [Bundle.Depth.checks,Bool.and_eq_true,List.all_eq_true] at extra
  obtain ⟨⟨⟨decl,no⟩,hosts⟩,each⟩ := extra
  have hit := (each (f,i) (List.mk_mem_zipIdx_iff_getElem?.mpr at')).2
  obtain ⟨code,body⟩ : ∃ code, f.body = some code := by
    cases body : f.body with
    | none => simp [Raw.beginAt,at',body] at start
    | some xs => exact ⟨xs,rfl⟩
  simp only [body,Option.all_some,base] at hit
  have gen : Machine.VC.conditions p i [] a.input obs a.world a.budget a.fuel true
      (GoalAt obs a i) := by
    have init : Machine.VC.initial p i [] = some (f,c,store) := by
      simp [Machine.VC.initial,at',start,prepared]
    refine ⟨pos,?_⟩
    rw [init]
    let b : Raw.Budget := ⟨a.budget.steps,depth⟩
    have cap := Raw.Ceiling.initial (b := b) positive at' body hit start
    exact transfer (b := b) (b' := a.budget) (s := Calls.boot f i store b)
      (t := Calls.boot f i store a.budget a.input) (Q := GoalAt obs a i p f) no hosts rfl
      (fun _ _ _ _ _ _ done => done) cap (.inl rfl) (Calls.bootSynced positive start)
      (Calls.bootSynced pos start) ⟨rfl,rfl⟩ (Machine.VC.equivalent.mpr ref)
  have keep := Bridge.extendEntry (a := job a i) (post := GoalAt obs a i) decl gen
  refine ⟨true,fun _ => trivial,functionIff.mpr ?_⟩
  apply Package.weaken _ (functionIff.mp keep)
  rintro _ _ _ _ ⟨_,_,done,next,_⟩
  exact ⟨done,next,rfl⟩

variable [Goal.Meaning]

theorem parent (ok : Bundle.Checked p f h draw main) :
    reference p obs a 6 h main GateRaw.Entry.blank 3 := by
  intro rs
  have safe := ok.allMain obs a.world rs a.budget.steps a.fuel
  dsimp only at safe
  cases ran : drive Raw.machine (Machine.engine obs) p h ⟨a.budget.steps,3⟩ a.fuel main
      ⟨Calls.boot h 6 GateRaw.Entry.blank ⟨a.budget.steps,3⟩,a.world,rs⟩ with
  | rejected => rw [ran] at safe; exact ⟨safe,rfl⟩
  | success =>
    rw [ran] at safe
    obtain ⟨_,val,used,x,last,_,legal,done,path,lo,hi,world,_⟩ := safe
    exact ⟨used,x,last,legal,done,path,lo,hi,world,val⟩

theorem worker (ok : Bundle.Checked p f h draw main) :
    reference p obs a 5 f draw GateRaw.initial 2 := by
  intro rs
  have safe := ok.allDraw obs a.world rs a.budget.steps a.fuel
  dsimp only at safe
  cases ran : drive Raw.machine (Machine.engine obs) p f ⟨a.budget.steps,2⟩ a.fuel draw
      ⟨Calls.boot f 5 GateRaw.initial ⟨a.budget.steps,2⟩,a.world,rs⟩ with
  | rejected => rw [ran] at safe; exact ⟨safe,rfl⟩
  | success =>
    rw [ran] at safe
    obtain ⟨_,used,x,last,val,_,legal,done,path,lo,hi,world,_⟩ := safe
    exact ⟨used,x,last,legal,done,path,lo,hi,world,val⟩

#print axioms extend
#print axioms worker
end Makoto.S1.HostReserve.VC.Scheduled.Gate
