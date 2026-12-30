import HostProjectedRankLend

/-! Recover the tracked false flag after a real local write, bounds
    check or reservation. A write to either tracked slot invalidates
    the fact. A direct call starts with facts about its own arguments. -/
namespace Makoto.S1.HostReserve.Projected.Controls
open Schema Raw Full HostLive HostBox
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g root : Func} {s t : Store} {i j k n fid depth r : Nat}
    {op : StmtKind} {o : Schema.Operand} {c : Config Window} {stack : Spine Window}
    {obs : Machine.Obs} {a : Request obs} {m z : HostBox.Memory obs} {d : HostBox.Change obs}
    {ids : List Nat} {hint : Option Nat} {args : List Arg} {oracle : Heap.Oracle}

theorem reset (ok : perform oracle p m (.Let i (.Use (.Const (.Bool false)))) = .ok d) :
    d.data.host.calls.live.store.locals[i]? = some (bit false) := by
  obtain ⟨_,ran,_,eq⟩ := source (m := m)
    (x := Calls.perform p m.host.calls (.Let i (.Use (.Const (.Bool false))))) ok
  simp only [Calls.perform,Calls.inside,Full.perform,compute,readOperand,constant,
    bindOk,mustOk,reqOk,pureOk,Prod.exists] at ran
  obtain ⟨_,_,_,_,_,⟨_,_,⟨_,_,rfl,rfl⟩,_,put,rfl⟩,rfl⟩ := ran
  letI : Goal.Meaning := ⟨fun _ _ => .unit,fun _ _ => False⟩
  rw [eq]
  exact Static.slotEq (Goal.assignSlot put).2

theorem leaveIndex {q : Schema.Place}
    (ok : perform oracle p m (.BoundsCheck j (.Copy k) q) = .ok d) (ne : i ≠ j) :
    d.data.host.calls.live.store.locals[i]? = m.host.calls.live.store.locals[i]? := by
  obtain ⟨_,ran,_,eq⟩ := source (m := m)
    (x := Calls.perform p m.host.calls (.BoundsCheck j (.Copy k) q)) ok
  simp only [Calls.perform,Calls.inside,Full.perform,bindOk,mustOk,reqOk,pureOk,
    Prod.exists] at ran
  obtain ⟨_,_,_,_,_,⟨_,_,_,_,read,rest⟩,rfl⟩ := ran
  split at rest <;> try contradiction
  rename_i i' s hit
  cases hit
  obtain ⟨rfl,_⟩ := copied read
  simp only [bindOk,mustOk,reqOk,pureOk] at rest
  obtain ⟨_,_,_,_,w,put,rfl⟩ := rest
  letI : Goal.Meaning := ⟨fun _ _ => .unit,fun _ _ => False⟩
  rw [eq]
  exact Static.slotNe (t := w) (Goal.assignSlot put).2 ne

theorem reserve {j : Nat} {dst : Option Nat} {ghosts : List Spec}
    (ok : perform oracle p m (.Call dst (.Fn j) args ghosts) = .ok d)
    (marked : HostReserve.marked p (.Call dst (.Fn j) args ghosts) = true)
    (projected : extra (.Call dst (.Fn j) args ghosts) = true)
    (held : Holds m.host.calls.live.store hint) :
    Holds d.data.host.calls.live.store
      (match (generalizing := false) dst,args with
      | some l,.Mut q::_ => hint.filter fun i => i != l && i != q.localId
      | _,_ => none) := by
  rcases casesOf ok with old | ⟨r,x,id,ids,t,prep,_,write,rfl⟩
  · rw [prior marked projected] at old
    contradiction
  have syntaxAt := (prepared prep).1
  simp only [Plan.call,StmtKind.Call.injEq] at syntaxAt
  obtain ⟨rfl,_,rfl,_⟩ := syntaxAt
  intro i same
  simp only [Option.filter_eq_some_iff,Bool.and_eq_true,bne_iff_ne] at same
  exact (write.slots.2.1 i same.2.1 same.2.2).trans (held i same.1)

theorem applied (held : Holds m.host.calls.live.store hint)
    (ok : perform oracle p m op = .ok d) :
    Holds d.data.host.calls.live.store (pass p hint op) := by
  unfold pass
  split
  · rintro _ eq
    cases eq
    exact reset ok
  · intro i same
    simp only [Option.filter_eq_some_iff,bne_iff_ne] at same
    exact (leaveIndex ok same.2).trans (held i same.1)
  · split
    · rename_i g fn
      split
      · rename_i ordinary
        simp only [Bool.and_eq_true,Option.isNone_iff_eq_none,Option.isSome_iff_exists] at ordinary
        obtain ⟨plain,_,body⟩ := ordinary
        exact forwarded fn body plain ok
      split
      · rename_i hit
        obtain ⟨marked,projected⟩ := Bool.and_eq_true_iff.mp hit
        exact reserve ok marked projected held
      · exact fun _ eq => nomatch eq
    · exact fun _ eq => nomatch eq
  · exact fun _ eq => nomatch eq

#print axioms reset
#print axioms leaveIndex
#print axioms reserve
#print axioms applied
end Makoto.S1.HostReserve.Projected.Controls
