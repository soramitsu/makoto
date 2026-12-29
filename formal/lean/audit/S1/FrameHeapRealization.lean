import FrameHeapAssignment

/-! Every successful assignment in tagged storage can be realized
    with addresses. Fresh allocations exist even with pending callers,
    temporary snapshots and arbitrary sharing among live slots. -/

namespace NativeProof.Frames.Storage.Memory
open CoreExec RuntimeFrame RuntimeTrace RuntimeEntry TypeErasure
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

private def addresses (s : File) : List Nat := s.toList.map fun x =>
  match x with
  | .shared a => a
  | _ => 0

variable {r : Roots} {h : Heap} {s : File} {i a : Nat}
    {x : Slot} {v : Value} {l : Live} {pl : Place} {o : TOp}

private theorem allocated (hit : s[i]? = some (Slot.shared a)) : a ∈ addresses s :=
  List.mem_map.mpr ⟨_,show Slot.shared a ∈ s.toList from by simpa using Array.mem_of_getElem? hit,rfl⟩

private theorem vacant (xs : List Nat) : ∃ a, a ∉ xs := by
  cases xs with
  | nil => exact ⟨0,by simp⟩
  | cons x xs =>
    refine ⟨(x::xs).max (by simp) + 1,?_⟩
    intro used
    exact Nat.not_succ_le_self _ (List.le_max_of_mem used)

theorem unused (r : Roots) (s : File) (i : Nat) : ∃ a, Free r s i a := by
  obtain ⟨a,out⟩ := vacant (r.saved ++ (r.stack.flatMap fun f => addresses f.slots) ++ addresses s)
  refine ⟨a,?_,?_⟩
  · rintro (held | ⟨f,member,j,hit⟩)
    · exact out (List.mem_append_left _ (List.mem_append_left _ held))
    exact out (List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨f,member,allocated hit⟩)))
  · intro j _ hit
    exact out (List.mem_append_right _ (allocated hit))

theorem canLoan (live : x.read h = .live l) (r : Roots) (s : File) (i : Nat) :
    ∃ h' y, Loan r s i h x h' y := by
  cases x with
  | uninit | ghost | unknown => cases live
  | borrowed a => exact ⟨_,_,.borrowed a⟩
  | shared a => exact ⟨_,_,.shared a⟩
  | val val =>
    cases val with
    | number t n => exact ⟨_,_,.number t n⟩
    | flag b => exact ⟨_,_,.flag b⟩
    | words xs =>
      obtain ⟨_,free⟩ := unused r s i
      exact ⟨_,_,.promote xs free⟩

theorem canModify (live : x.read h = .live l) (r : Roots) (s : File) (i : Nat) (v : Value) :
    ∃ h' y, Modify r s i h v x h' y := by
  cases x with
  | uninit | ghost | unknown => cases live
  | borrowed a => exact ⟨_,_,.clone a⟩
  | val old => exact ⟨_,_,.owned old⟩
  | shared a =>
    obtain ⟨_,free⟩ := unused r s i
    exact ⟨_,_,.arc a free⟩

theorem present (hit : fetch (cells h s) i = some l) :
    ∃ x, s[i]? = some x ∧ x.read h = .live l := by
  simp only [fetch,cells,Array.getElem?_map,Option.bind_eq_some_iff,
      Option.map_eq_some_iff] at hit
  obtain ⟨c,⟨x,found,eq⟩,yes⟩ := hit
  cases c <;> simp [Cell.executable] at yes
  subst l
  exact ⟨x,found,eq⟩

variable {t : Locals}

theorem canUse (ok : operand (cells h s) o = some (l,t)) (r : Roots) :
    ∃ h' u y, Operand r h s o h' u y ∧ cells h' u = t := by
  cases o with
  | number ty n => cases ok; exact ⟨_,_,_,.number ty n,rfl⟩
  | bool b => cases ok; exact ⟨_,_,_,.flag b,rfl⟩
  | copy i =>
    change loan (cells h s) i = some (l,t) at ok
    obtain ⟨_,hit,_⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,atSlot,live⟩ := present hit
    obtain ⟨_,_,used⟩ := canLoan live r s i
    obtain ⟨_,_,_,done⟩ := snapshot atSlot used
    exact ⟨_,_,_,.copy atSlot used,congrArg Prod.snd (Option.some.inj (done.symm.trans ok))⟩

private theorem canAssign (ok : assign (cells h s) pl o = some t) (r : Roots) :
    ∃ h' u, Assign r h s pl o h' u := by
  rcases pl with ⟨d,idx⟩
  cases idx with
  | none =>
    simp only [assign,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨⟨_,_⟩,got,put⟩ := ok
    obtain ⟨h',u,y,used,same⟩ := canUse got r
    rw [← same] at put
    have fits : d < u.size := by
      apply Classical.byContradiction
      intro nope
      simp [store,cells,nope] at put
    exact ⟨_,_,.whole used (Array.getElem?_eq_getElem fits)⟩
  | some j =>
    simp only [assign,reads,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨v,rhs,ok⟩ := ok
    cases v with
    | flag | words => cases ok
    | number ty n =>
      obtain ⟨v,index,ok⟩ := Option.bind_eq_some_iff.mp ok
      cases v with
      | flag | words => cases ok
      | number tag i =>
        obtain ⟨root,base,ok⟩ := Option.bind_eq_some_iff.mp ok
        obtain ⟨x,hit,live⟩ := present base
        cases arr : root.value with
        | flag | number => simp [arr] at ok
        | words xs =>
          simp only [arr,Option.bind_eq_some_iff] at ok
          obtain ⟨_,valid,_⟩ := ok
          have array : x.contents h = some (.words xs) := by
            rw [← slotValue,live]
            simp [Cell.value,Cell.executable,arr]
          obtain ⟨_,_,write⟩ := canModify live r s d (.words (xs.set i n))
          exact ⟨_,_,.indexed rhs index hit array (by simpa [guard] using valid) write⟩

theorem realize (r : Roots) :
    assign (cells h s) pl o = some t ↔
    ∃ h' u, Assign r h s pl o h' u ∧ cells h' u = t := by
  constructor
  · intro ok
    obtain ⟨h',u,done⟩ := canAssign ok r
    exact ⟨h',u,done,Option.some.inj ((assignment done).2.symm.trans ok)⟩
  · rintro ⟨h',u,done,rfl⟩
    exact (assignment done).2

run_cmd do
  checkNativeProofAxioms ``unused
  checkNativeProofAxioms ``realize

end NativeProof.Frames.Storage.Memory
