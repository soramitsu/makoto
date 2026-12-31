import HostProjectedRangeLend

/-! Transport bounds across local operations and actual reservations.
    A reservation leaves every distinct local untouched on either reply. -/
namespace Makoto.S1.HostReserve.Projected.Ranges
open Schema Raw Full HostLive HostBox Controls
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g root : Func} {s t : Store} {i j k n fid depth r : Nat}
    {op : StmtKind} {o : Schema.Operand} {c : Config Window} {stack : Spine Window}
    {obs : Machine.Obs} {a : Request obs} {m z : HostBox.Memory obs} {d : HostBox.Change obs}
    {ids : List Nat} {hint : Option Nat} {args : List Arg} {oracle : Heap.Oracle}
    {facts : Facts} {x : Int}

def plain : StmtKind → Bool
  | .Let .. | .Assign .. | .BoundsCheck .. | .If .. | .While .. | .Drop .. => true
  | _ => false

theorem ordinary (h : Valid m.host.calls.live.store facts)
    (localOp : plain op = true) (ok : perform oracle p m op = .ok d) :
    Valid d.data.host.calls.live.store (update facts op) := by
  have raw : simple m (Calls.perform p m.host.calls op) = .ok d := by
    cases op <;> try contradiction
    all_goals exact ok
  obtain ⟨_,ran,_,eq⟩ := source raw
  rw [eq]
  cases op <;> try contradiction
  all_goals
    simp only [Calls.perform,bindOk,mustOk,reqOk,pureOk] at ran
    obtain ⟨_,_,_,_,_,inside,rfl⟩ := ran
    exact localStep h inside

def forget : Facts := fun _ _ => false

theorem noneValid : Valid s forget := fun _ _ _ eq => nomatch eq

def keep (facts : Facts) (dst : Option Nat) (args : List Arg) : Facts :=
  match dst,args with
  | some l,.Mut q::_ => fun i n => i != l && i != q.localId && facts i n
  | _,_ => forget

theorem kept {dst : Option Nat} {ghosts : List Spec} (h : Valid m.host.calls.live.store facts)
    (ok : perform oracle p m (.Call dst (.Fn j) args ghosts) = .ok d)
    (marked : HostReserve.marked p (.Call dst (.Fn j) args ghosts) = true)
    (projected : extra (.Call dst (.Fn j) args ghosts) = true) :
    Valid d.data.host.calls.live.store (keep facts dst args) := by
  rcases casesOf ok with old | ⟨r,x,id,ids,t,prep,_,write,rfl⟩
  · rw [prior marked projected] at old
    contradiction
  have syntaxAt := (prepared prep).1
  simp only [Plan.call,StmtKind.Call.injEq] at syntaxAt
  obtain ⟨rfl,_,rfl,_⟩ := syntaxAt
  intro i n j yes hit
  simp only [keep,Bool.and_eq_true,bne_iff_ne] at yes
  exact h i n j yes.2 ((write.slots.2.1 i yes.1.1 yes.1.2).symm.trans hit)

#print axioms ordinary
#print axioms noneValid
#print axioms kept
end Makoto.S1.HostReserve.Projected.Ranges
