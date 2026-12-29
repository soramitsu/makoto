import HostHeapRecurControl

/-! Every positive activation charges six steps before entering
    the child. Only the box call may change the allocation cursor.
    The saved control stack points directly at the caller's return. -/
namespace Makoto.S1.HostReserve.VC.Recur
open Schema Raw Full HostLive HostBox
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192

open Count (num ty resultTy Pool site readNum readBit writeSlot fitsNum numberLive free grantValue)


variable {j : Job} {h : Header} {s : Scope} {r u : Pool} {i id t cost : Nat}
    {finish : Point → Prop} {ids : List Nat}

def start (h : Header) (s : Scope) (t : Nat) (r : Pool) (i : Nat) : Point :=
  ⟨s.cfg h t (h.outer 0),initial s h r i⟩

def stop (h : Header) (s : Scope) (t : Nat) (r : Pool) (i : Nat) : Point :=
  ⟨s.cfg h t (h.atEnd i),completed s h r i⟩

theorem dive (ok : Layout j.p j.f h) (saved : s.Valid j.p) (bound : i+1 < 2^64)
    (room : t < j.b.steps) (depth : s.frames.length+1 < j.b.depth)
    (space : 0 < s.room)
    (after : finish (start h (s.push h r i) (t+1) (childPool r) i)) :
    j.Prefix ⟨s.cfg h t (h.arm 3),computed s h r i⟩ 1 finish := by
  apply instruction (op := recur h.fid) (siteId := 5) (span := h.invoke)
    (y := ⟨h.body,4⟩) (a := {}) (m := .call)
    (d := (s.push h r i).cfg h (t+1) (h.outer 0))
    (out := fun _ => initial (s.push h r i) h (childPool r) i)
    rfl room rfl (fun _ _ => invoked ok space) _
    (fun _ => initShape ok (pushed ok saved bound) (by omega)) (fun _ => here after)
  have small : ¬s.frames.length+1 ≥ j.b.depth := Nat.not_le.mpr depth
  simp only [Raw.plan,recur,Raw.invoke,ok.index,ok.code,Raw.act,Scope.cfg,small,
    ite_false]
  rfl

theorem down (ok : Layout j.p j.f h) (saved : s.Valid j.p) (bound : i+1 < 2^64)
    (stock : r.stock = id::ids) (room : t+6 ≤ j.b.steps)
    (depth : s.frames.length+1 < j.b.depth) (space : 0 < s.room)
    (later : ∀ grant, let u := r.done id grant
      finish (start h (s.push h u i) (t+6) (childPool u) i)) :
    j.Prefix (start h s t r (i+1)) 6 finish := by
  have smaller : i < 2^64 := by omega
  apply enter ok saved bound (by omega)
  change j.Prefix ⟨s.cfg h (t+2) (h.arm 0),tested s h r (i+1)⟩ 4 finish
  refine instruction (op := request h.primitive) (siteId := 2) (span := h.allocate)
    (y := ⟨h.body,1⟩) (a := {}) (m := .next) (d := s.cfg h (t+3) (h.arm 1))
    (out := allocated s h r (i+1) id) rfl (by omega) rfl
    (fun _ _ => requested ok stock) ?_ (fun _ => allocationShape ok saved bound) ?_
  · change Raw.act machine j.b _ (Raw.invoke j.p {} h.primitive false) = _
    rw [ok.leaf]
    rfl
  intro grant
  let u := r.done id grant
  apply linear (op := release) (siteId := 3) (span := h.discard) (y := ⟨h.body,2⟩)
    (z := tested s h u (i+1)) rfl (by omega) rfl (fun _ _ => discarded ok)
    (testShape ok saved bound)
  apply linear (op := dec) (siteId := 4) (span := h.subtract) (y := ⟨h.body,3⟩)
    (z := computed s h u i) rfl (by omega) rfl (fun _ _ => decreased ok smaller)
    (computedShape ok saved bound)
  exact dive ok saved bound (by omega) depth space (later grant)

theorem base (ok : Layout j.p j.f h) (saved : s.Valid j.p) (room : t+2 ≤ j.b.steps) :
    j.Prefix (start h s t r 0) 3 (fun x => x = stop h s (t+2) r 0) := by
  apply enter ok saved (by decide) room
  exact pop rfl (testShape ok saved (by decide)) (here rfl)

#print axioms dive
#print axioms down
#print axioms base

end Makoto.S1.HostReserve.VC.Recur
