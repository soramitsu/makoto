import TrajectoryFlat

/-! On a successful projected run, the machine with one writable memory
reaches exactly the corresponding state, including every untouched byte.
The relation is parametric in the program's table and in the contents
or absence of all bytes outside the loaded footprint. -/
namespace NiuePay.Trajectory.Flat
open RetailDecode (Memory Effect Transfer execute updated)
open SailEntry (destination)
open RetailTraceData (pages)
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 8192

theorem stackUpdate (fixed : Memory) (s : Machine) (pc : Nat) (r : Reg) (a : Transfer)
    (within : base ≤ a.address ∧ a.address+a.bytes ≤ base+4096) :
    store (bytes fixed s) a =
    bytes fixed (⟨pc,r,write s.1.stack (a.address-base) a.bytes a.value,true⟩,s.2) := by
  funext i
  simp only [store,bytes,written]
  by_cases hit : a.address ≤ i ∧ i < a.address+a.bytes
  · rw [if_pos hit,if_pos (by omega),if_pos (by omega)]
    rw [show i-base-(a.address-base) = i-a.address by omega]
  rw [if_neg hit]
  split
  · rw [if_neg (by omega)]
  rfl

theorem outputUpdate (fixed : Memory) (s : Machine) (pc : Nat) (r : Reg) (a : Transfer)
    (within : destination ≤ a.address ∧ a.address+a.bytes ≤ destination+96) :
    store (bytes fixed s) a =
    bytes fixed (⟨pc,r,s.1.stack,true⟩,write s.2 (a.address-destination) a.bytes a.value) := by
  funext i
  simp only [store,bytes,written,base,destination]
  unfold destination at within
  by_cases hit : a.address ≤ i ∧ i < a.address+a.bytes
  · rw [if_pos hit,if_neg (by omega),if_pos (by omega),if_pos (by omega)]
    rw [show i-0x330000fa0-(a.address-0x330000fa0) = i-a.address by omega]
  rw [if_neg hit]
  split
  · rfl
  split
  · rw [if_neg (by omega)]
  rfl

variable {img : Image} {n i : Nat} {s t : Machine} {o : Dispatch.Origin}

theorem commitEq {e : Effect} (h : retire i s e = some t) (img : Image) (extra : Memory) :
    commit (layout img extra s) e = layout img extra t := by
  cases d : e.data with
  | none =>
    simp only [retire,d,Option.pure_def,Option.some.injEq] at h
    subst t
    simp only [commit,d]
    rfl
  | some a =>
    cases st : a.store with
    | false =>
      simp only [retire,d,st,Bool.false_eq_true,if_false,Option.pure_def,Option.some.injEq] at h
      subst t
      simp only [commit,d,st,Bool.false_eq_true,if_false]
      rfl
    | true =>
      simp only [retire,d,st,if_true] at h
      simp only [commit,d,st,if_true,layout]
      split at h
      · rename_i bound
        simp only [Option.pure_def,Option.some.injEq] at h
        subst t
        rw [stackUpdate _ _ e.next (flatten (updated e.writes (inflate s.1.regs))) a bound]
      obtain ⟨_,_,r⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_,g,u⟩ := Option.bind_eq_some_iff.mp r
      simp only [guard] at g
      split at g
      · rename_i bound
        simp only [Option.pure_def,Option.some.injEq] at u
        subst t
        rw [outputUpdate _ _ e.next (flatten (updated e.writes (inflate s.1.regs))) a bound.2.2]
      contradiction

def effect (o : Dispatch.Origin) (s : State) : Option Effect := do
  let w ← fetch s.bytes s.pc
  Dispatch.decode o (inflate s.regs) s.bytes s.pc w

theorem observes (o : Dispatch.Origin) (s : State) :
    step o s = (effect o s).map (commit s) := by
  simp only [step,effect,bind]
  cases fetch s.bytes s.pc with
  | none => rfl
  | some w =>
    simp only [Option.bind_some]
    cases Dispatch.decode o (inflate s.regs) s.bytes s.pc w <;> rfl

theorem retired (ok : projected o img i s = some t) :
    ∃ e, retire i s e = some t ∧ ∀ origin extra, effect origin (layout img extra s) = some e := by
  have valid : SailPath.located s.1.pc = true := by
    apply Classical.byContradiction
    intro bad
    simp [projected,guard,bad,failure] at ok
  have site := Dispatch.loaded valid
  simp only [projected,guard,valid,if_true,Option.pure_def,bind,Option.bind_some,
    Dispatch.faithful o _ _ site] at ok
  obtain ⟨e,dec,h⟩ := Option.bind_eq_some_iff.mp ok
  refine ⟨e,h,?_⟩
  intro origin extra
  unfold effect
  rw [show (layout img extra s).pc = s.1.pc by rfl,fetched valid]
  simp only [bind,Option.bind_some,Dispatch.faithful origin _ _ site]
  apply extendedStep _ dec
  split
  · exact vector img extra s
  exact caller img extra s

theorem simulation (origin : Dispatch.Origin) (ok : projected o img i s = some t) (extra : Memory) :
    step origin (layout img extra s) = some (layout img extra t) := by
  obtain ⟨e,h,effectEq⟩ := retired ok
  rw [observes,effectEq,Option.map_some,commitEq h]

theorem trajectory (origin : Dispatch.Origin) (ok : run (projected o img) n i s = some t) (extra : Memory) :
    advance origin n (layout img extra s) = some (layout img extra t) := by
  induction n generalizing s i with
  | zero =>
    change some s = some t at ok
    cases ok
    rfl
  | succ n ih =>
    change (projected o img i s).bind (run (projected o img) n (i+1)) = some t at ok
    obtain ⟨x,first,rest⟩ := Option.bind_eq_some_iff.mp ok
    change (step origin (layout img extra s)).bind (advance origin n) = _
    rw [simulation origin first]
    exact ih rest

#print axioms stackUpdate
#print axioms outputUpdate
#print axioms commitEq
#print axioms observes
#print axioms retired
#print axioms simulation
#print axioms trajectory
end NiuePay.Trajectory.Flat
