import HiddenState

/-! Byte order and transport for a normal instruction body. The code fetch
is separate. These are data events, in chronological order, including
repeated reads and stores that leave a byte unchanged. -/
namespace NiuePay.OperationalStep
open SegmentReplay (Addr View)
set_option autoImplicit false

structure MemoryEvent where
  writing : Bool
  address : Addr
  value : BitVec 8
  deriving DecidableEq, Repr

abbrev Normal := View → Nat → List MemoryEvent × Option View

/-- Perform one recorded access. The location must already exist even
on a write. A failed read or an unmapped address aborts the instruction. -/
def access (mem : SegmentRetail.Bytes) (e : MemoryEvent) : Option SegmentRetail.Bytes := do
  let old ← mem e.address
  if e.writing then
    return fun p => if p = e.address then some e.value else mem p
  else if old = e.value then return mem else none

def applyEvents (mem : SegmentRetail.Bytes) (log : List MemoryEvent) :=
  log.foldlM access mem

theorem beginReplay (mem : SegmentRetail.Bytes) : applyEvents mem [] = some mem := rfl

theorem next (mem : SegmentRetail.Bytes) (e : MemoryEvent) (log : List MemoryEvent) :
    applyEvents mem (e :: log) = (access mem e).bind (fun m => applyEvents m log) := rfl

theorem append (mem : SegmentRetail.Bytes) (l r : List MemoryEvent) :
    applyEvents mem (l ++ r) = (applyEvents mem l).bind (fun m => applyEvents m r) := by
  induction l generalizing mem with
  | nil => rfl
  | cons e l ih =>
    rw [List.cons_append,next,next]
    cases access mem e with
    | none => rfl
    | some t => exact ih t

theorem preserve {mem out : SegmentRetail.Bytes} {log : List MemoryEvent} {a : Addr}
    (ok : applyEvents mem log = some out)
    (off : ∀ e ∈ log, e.writing = true → e.address ≠ a) : out a = mem a := by
  induction log generalizing mem with
  | nil =>
    have eq : mem = out := Option.some.inj ok
    rw [eq]
  | cons e log ih =>
    rw [next] at ok
    cases done : access mem e with
    | none => rw [done] at ok; cases ok
    | some t =>
      rw [done,Option.bind_some] at ok
      rw [ih ok (fun j hj => off j (List.mem_cons_of_mem _ hj))]
      unfold access at done
      cases found : mem e.address with
      | none => simp [found] at done
      | some v =>
        by_cases dir : e.writing = true
        · have away := Ne.symm (off e List.mem_cons_self dir)
          simp [found,dir] at done
          simp only [← done, if_neg away]
        · by_cases same : v = e.value
          · simp [found,dir,same] at done
            rw [done]
          · simp [found,dir,same] at done

theorem writeOfChange {mem out : SegmentRetail.Bytes} {log : List MemoryEvent} {a : Addr}
    (ok : applyEvents mem log = some out) (changed : out a ≠ mem a) :
    ∃ e ∈ log, e.writing = true ∧ e.address = a := by
  apply Classical.byContradiction
  intro no
  exact changed (preserve ok (fun e h w eq => no ⟨e,h,w,eq⟩))

theorem controls :
    let base := fun _ : Addr => some (12 : BitVec 8)
    applyEvents base [⟨false,9,11⟩] = none ∧
    applyEvents base [⟨true,9,5⟩,⟨false,9,12⟩] = none ∧
    applyEvents (fun _ => none) [⟨true,9,5⟩] = none ∧
    ((applyEvents base [⟨true,9,5⟩,⟨false,9,5⟩]).bind (· 9)) = some 5 :=
  ⟨rfl,rfl,rfl,rfl⟩

#print axioms beginReplay
#print axioms next
#print axioms append
#print axioms preserve
#print axioms writeOfChange
#print axioms controls
end NiuePay.OperationalStep
