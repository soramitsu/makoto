import HostFlowCeiling

/-! A depth bound for any selection, including recursive call cycles.
    The raw machine can add at most one frame per charged tick. -/
namespace Makoto.S1.HostLive.StaticFlow.Dynamic
open Schema Raw Full
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

variable {p : Schema.Program} {f : Func} {code : Block} {b : Raw.Budget}
    {root : Origin} {slots : List Nat} {c z : Raw.Config Window} {m : Calls.State}
    {obs : Machine.Obs} {s t : Machine.Memory obs} {n k i ticks : Nat}

/-- This inequality covers every event, including suspension,
    a failed call, an unlock on return, or a control-only step. -/
theorem frames {C : Type} (cur : Raw.Cursor C) (p : Schema.Program)
    (b : Raw.Budget) (a : Advice) (u : Raw.Config C) :
    let v := (Raw.step cur p b a u).state
    v.saved.length + u.ticks ≤ u.saved.length + v.ticks := by
  have actBound : ∀ (r : Raw.Config C) (op : Raw.Op),
      (Raw.act cur b r op).state.saved.length ≤ r.saved.length + 1 ∧
      (Raw.act cur b r op).state.ticks = r.ticks := by
    intro r op
    obtain ⟨live,saved,ticks⟩ := r
    cases saved <;> cases op <;> simp only [Raw.act,Raw.moving,Raw.stop,Raw.Config.set] <;>
      (repeat' split) <;> simp <;> omega
  dsimp only [Raw.step]
  cases top : u.live.stack with
  | nil => simp [Raw.dispatch,Raw.stop]
  | cons h rest =>
    cases h with
    | block x =>
      rw [Raw.dispatch]
      cases tag : cur.fetch x with
      | none => simp [Raw.fetch,Raw.moving,Raw.Config.set]
      | some pair =>
        obtain ⟨stmt,next⟩ := pair
        rw [Raw.fetch]
        split
        · simp
        dsimp only
        split
        · simp [Raw.stop]
        have r := actBound {u with live := {u.live with
          stack := .block next :: rest, waited := false}, ticks := u.ticks+1} (Raw.plan p a stmt)
        rw [r.2]
        exact Nat.le_trans (Nat.add_le_add_right r.1 u.ticks) (by simp; omega)
    | loop l phase _ =>
      cases phase <;> simp only [Raw.dispatch,Raw.phaseStep] <;>
        (repeat' split) <;> simp [Raw.moving,Raw.stop,Raw.Config.set]

theorem pathFrames (path : Full.Live machine (Machine.engine obs) p f b k c s z t) :
    z.saved.length + c.ticks ≤ c.saved.length + z.ticks := by
  induction path with
  | here => exact Nat.le_refl _
  | @more _ source _ _ _ d _ _ ih =>
    have h := frames machine p b d.advice source
    dsimp only at h
    omega

theorem available (inv : Inv slots.contains root p b c m)
    (cost : c.saved.length ≤ c.ticks) (room : c.ticks + 1 < b.depth) :
    0 < m.room := by
  obtain ⟨_,active⟩ := inv
  obtain ⟨size,height,_⟩ := active.synced
  unfold Calls.State.depth at height
  omega

theorem noDepthStop (proof : Safe slots.contains root p f b n c s)
    (start : c.saved.length ≤ c.ticks) (depth : b.steps < b.depth)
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
  obtain ⟨_,_,_,_,_,_,_,_,_,top,_,found⟩ := atCall
  simp only [Full.spent,top,found,Option.isSome_some,Bool.true_and,decide_eq_false_iff_not] at unspent
  have bound := pathFrames path
  have room := available (reached k z t path).1 (by omega) (by omega)
  omega

/-- Above the control rank, a limit must come from the statement
    clock. Recursive edges require no separate static ceiling scan. -/
theorem fromBytes {bs : List UInt8} {fid : Nat}
    (read : decodeAll bs = some p) (ok : selection p slots = true) (inside : fid ∈ slots)
    (index : p.fns[fid]? = some f) (body : f.body = some code) :
    (∀ q, Represents bs q ↔ q = p) ∧
    ∀ args, Static.Admissible p f args → ∀ b : Raw.Budget, b.steps < b.depth →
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
  refine ⟨unique,fun args typed b depth input => ?_⟩
  obtain ⟨s,x,eq,prep,safety⟩ := protect args typed b (by omega) input
  rw [body] at eq
  cases eq
  refine ⟨s,prep,fun obs w rs n => ?_⟩
  have proof := safety obs w rs n
  exact ⟨proof,fun room _ _ bad => noDepthStop proof (Nat.le_refl _) depth room bad⟩

#print axioms frames
#print axioms pathFrames
#print axioms available
#print axioms noDepthStop
#print axioms fromBytes
end Makoto.S1.HostLive.StaticFlow.Dynamic
