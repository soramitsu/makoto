import HostFlowBytes
import HostDepthStep

/-! A structural depth certificate for a selected entry. The bound
    covers every branch and every choice of admitted host replies. -/
namespace Makoto.S1.HostLive.StaticFlow
open Schema Raw Full
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {p : Schema.Program} {f : Func} {code : Block} {b : Raw.Budget}
  {root : Origin} {slots : List Nat} {c z : Raw.Config Window} {m : Calls.State}
  {obs : Machine.Obs} {s t : Machine.Memory obs} {n k i ticks : Nat}

theorem larger {d e : Nat} (enough : d ≤ e) (pass : Ceiling.scan p n d code = true) :
    Ceiling.scan p n e code = true := by
  induction n generalizing code d e with
  | zero => contradiction
  | succ n ih =>
    rw [Ceiling.scan,List.all_eq_true] at pass ⊢
    intro x mem
    have test := pass x mem
    cases tag : x.kind <;> simp only [tag] at test ⊢
    case Call _ target _ _ =>
      cases target
      split at test <;> simp_all only [Bool.and_eq_true,decide_eq_true_eq]
      exact ⟨by omega,ih (by omega) test.2⟩
    case WithLock =>
      split at test <;> simp_all only [Bool.and_eq_true,decide_eq_true_eq]
      exact ⟨by omega,ih (by omega) test.2⟩
    case If | While =>
      simp only [Bool.and_eq_true] at test ⊢
      exact ⟨ih enough test.1,ih enough test.2⟩
    case Switch =>
      exact List.all_eq_true.mpr fun y h => ih enough (List.all_eq_true.mp test y h)
    all_goals rfl

theorem ceilingLive (initial : Ceiling.valid machine p b.depth c)
    (path : Full.Live machine (Machine.engine obs) p f b k c s z t) :
    Ceiling.valid machine p b.depth z := by
  induction path with
  | here => exact initial
  | @more j source target before after d go _ ih =>
    exact ih (Ceiling.stepOK (b := b) initial d.advice).2

/-- For checked selections, reaching a direct call with no available
    frame causes the depth abort in the independent control semantics. -/
theorem depthAbort (selected : selection p slots = true)
    (inv : Inv slots.contains root p b c m) (atCall : AtCall slots.contains c)
    (spent : Full.spent machine b c = false) (none : m.room = 0) :
    (Raw.step machine p b {} c).status = .abort .depth := by
  obtain ⟨_,current⟩ := inv
  obtain ⟨size,height,_,_⟩ := current.synced
  obtain ⟨x,tail,dst,j,args,ghosts,site,span,next,top,allowed,found⟩ := atCall
  obtain ⟨g,fn,ok⟩ := member selected (List.contains_iff_mem.mp allowed)
  obtain ⟨body,eq,_⟩ := (functionParts ok).2.2.2
  have left : c.ticks < b.steps := by
    simp only [Full.spent,top,found,Option.isSome_some,Bool.true_and,decide_eq_false_iff_not] at spent
    omega
  have full : c.saved.length + 1 ≥ b.depth := by simp only [Calls.State.depth] at height; omega
  rw [Static.fetched' top found left rfl,Calls.planCall rfl fn eq]
  simp [Raw.act,full]

theorem onlyStepLimit (selected : selection p slots = true)
    (initial : Ceiling.valid machine p b.depth c)
    (proof : Safe slots.contains root p f b n c s)
    (fuel : Raw.rank b c < n)
    (bad : Full.drive machine (Machine.engine obs) p f b n c s = .rejected .limit i ticks) :
    ∃ k z t, Full.Live machine (Machine.engine obs) p f b k c s z t ∧
      k < n ∧ Full.spent machine b z = true ∧
      i = Full.place machine z.live.stack ∧ ticks = z.ticks + 1 := by
  obtain ⟨reached,⟨_,run,_⟩ | ⟨_,_,_,run,_,_,stop⟩⟩ := proof
  · rw [bad] at run; contradiction
  rw [bad] at run
  cases run
  obtain ⟨k,z,t,path,less,limit,rest⟩ := stop rfl fuel
  rcases limit with time | ⟨unspent,zero,atCall,_⟩
  · exact ⟨k,z,t,path,less,time,rest⟩
  · have abort := depthAbort selected (reached k z t path).1 atCall unspent zero
    exact ((Ceiling.stepOK (b := b) (ceilingLive initial path) {}).1 abort).elim

/-- From the decoded entry bytes to every run with at least the checked
    stack capacity. A limit above the control rank must spend a step. -/
theorem boundedEntry {bs : List UInt8} {fid extra fuel : Nat}
    (read : decodeAll bs = some p) (ok : selection p slots = true) (inside : fid ∈ slots)
    (index : p.fns[fid]? = some f) (body : f.body = some code)
    (scan : Ceiling.scan p fuel extra code = true) :
    (∀ q, Represents bs q ↔ q = p) ∧
    ∀ args, Static.Admissible p f args → ∀ b : Raw.Budget, extra < b.depth →
    ∀ input : Calls.Oracle, ∃ store, Calls.prepare p f args = some store ∧
    ∀ (obs : Machine.Obs) (w : Effects.World) (rs : Machine.Tape obs) (n : Nat),
      let c : Raw.Config Window := ⟨Raw.start machine fid code,[],0⟩
      let s : Machine.Memory obs := ⟨Calls.boot f fid store b input,w,rs⟩
      Safe slots.contains ⟨f,args⟩ p f b n c s ∧
        (Raw.rank b c < n → ∀ i ticks, Full.drive machine (Machine.engine obs) p f b n c s =
          .rejected .limit i ticks →
          ∃ k z t, Full.Live machine (Machine.engine obs) p f b k c s z t ∧ k < n ∧
            Full.spent machine b z = true ∧ i = Full.place machine z.live.stack ∧
            ticks = z.ticks + 1) := by
  obtain ⟨unique,each⟩ := fromSelection read ok
  obtain ⟨g,slot,_,protect⟩ := each fid inside
  rw [index] at slot
  cases slot
  refine ⟨unique,fun args typed b more input => ?_⟩
  have depth : 0 < b.depth := by omega
  obtain ⟨s,x,eq,prep,safety⟩ := protect args typed b depth input
  rw [body] at eq
  cases eq
  have cap : Ceiling.valid machine p b.depth ⟨Raw.start machine fid code,[],0⟩ :=
    Ceiling.initial depth index body (larger (e := b.depth-1) (by omega) scan) (by simp [Raw.beginAt,index,body])
  refine ⟨s,prep,fun obs w rs n => ?_⟩
  have proof := safety obs w rs n
  exact ⟨proof,fun room _ _ bad => onlyStepLimit ok cap proof room bad⟩

#print axioms boundedEntry
#print axioms larger
#print axioms ceilingLive
#print axioms depthAbort
#print axioms onlyStepLimit
end Makoto.S1.HostLive.StaticFlow
