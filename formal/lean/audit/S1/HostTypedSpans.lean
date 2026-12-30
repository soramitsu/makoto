import HostFlowBytes
import HostHeapBridge
import DataGoalRun

/-! Recover the sizes of all exclusive slices at a successful return.
    The selected set must be closed under calls. In particular the
    Workspace traversal can call both itself and the combining function.
    The projection requires the two extra allocation intrinsics absent. -/
namespace Makoto.S1.HostLive.StaticFlow.LoanLengths
open Schema Raw Full Goal
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 8192

variable {obs : Machine.Obs} {p : Schema.Program} {f : Func} {a : HostBox.Request obs}
  {code : Raw.Block} {out : Full.Answer Window (HostBox.Memory obs) Full.Value}
  {k i : Nat} {d : Schema.LocalDecl}

def candidates (p : Schema.Program) : List Nat :=
  (List.range p.fns.length).filter fun i => (p.fns[i]?).any fun g => accepts p g (fun _ => true)

def needed (p : Schema.Program) (f : Func) :=
  (List.range f.locals.length).any fun k => exclusive f k &&
    (f.locals[k]?).any (fun d => Static.sliced p d.ty)

def scan (p : Schema.Program) :=
  let ids := candidates p
  (List.range p.fns.length).all fun i => (p.fns[i]?).all fun f =>
    !(f.body.isSome && needed p f) ||
      (HostReserve.Bridge.absent p && ids.contains i && selection p ids)

theorem selected (ok : scan p = true) (idx : p.fns[i]? = some f)
    (body : f.body = some code) (loan : exclusive f k = true)
    (decl : f.locals[k]? = some d) (slice : Static.sliced p d.ty = true) :
    HostReserve.Bridge.absent p = true ∧ i ∈ candidates p ∧ selection p (candidates p) = true := by
  have here : needed p f = true := List.any_eq_true.mpr
    ⟨k,List.mem_range.mpr (List.getElem?_eq_some_iff.mp decl).choose,by simp [loan,decl,slice]⟩
  have valid := List.all_eq_true.mp ok i (List.mem_range.mpr (List.getElem?_eq_some_iff.mp idx).choose)
  simpa [idx,body,here,List.contains_iff_mem,and_assoc] using valid

theorem lengths {ids : List Nat} (free : HostReserve.Bridge.absent p = true)
    (inside : a.fid ∈ ids) (sel : selection p ids = true) (idx : p.fns[a.fid]? = some f)
    (good : Static.Admissible p f a.args) (run : HostReserve.enter p a = .success out) :
    Origin.lengths ⟨f,a.args⟩ p out.memory.host.calls := by
  obtain ⟨g,index,accepted⟩ := member sel inside
  cases Option.some.inj (index.symm.trans idx)
  unfold HostReserve.enter at run
  split at run <;> try contradiction
  rename_i depth
  obtain ⟨s,block,body,prep,ready⟩ := selectedEntry (closedCalls sel) accepted idx
    a.args good a.budget (Nat.pos_of_ne_zero depth) a.input
  simp only [idx,Raw.beginAt,body,Option.bind_eq_bind,Option.bind_some,Option.pure_def,prep] at run
  let start : Machine.Memory obs := ⟨Calls.boot f a.fid s a.budget a.input,a.world,a.tape⟩
  let stock := (HostBox.start a f s).stock
  change drive machine (HostReserve.engine obs a.oracle) p f a.budget a.fuel
    ⟨Raw.start machine a.fid block,[],0⟩ (HostReserve.Bridge.add a.next stock start) = .success out at run
  rw [HostReserve.Bridge.exactRun free] at run
  rcases (ready obs a.world a.tape a.fuel).2 with ⟨ans,pass,_,lens⟩ | ⟨_,_,_,bad,_⟩
  · unfold start at run
    rw [pass] at run
    cases run
    exact lens
  unfold start at run
  rw [bad] at run
  contradiction

theorem spans (ok : scan p = true) (idx : p.fns[a.fid]? = some f)
    (body : f.body = some code) (good : Static.Admissible p f a.args)
    (run : HostReserve.enter p a = .success out) :
    Goal.Spans p f a.args out.memory.host.calls.live.store := by
  intro k v d loan arg decl slice
  obtain ⟨free,inside,sel⟩ := selected ok idx body loan decl slice
  have param : k ∈ Calls.mutsOf f := by
    obtain ⟨q,atParam,mode⟩ := (Option.any_eq_true ..).mp loan
    rw [Calls.paramsMem]
    exact ⟨k,q,atParam,of_decide_eq_true mode,by simp⟩
  obtain ⟨x,atSlot,size⟩ := lengths free inside sel idx good run k
    param d decl slice
  simp [slot,atSlot,size,Calls.sizes,arg]

#print axioms selected
#print axioms lengths
#print axioms spans
end Makoto.S1.HostLive.StaticFlow.LoanLengths
