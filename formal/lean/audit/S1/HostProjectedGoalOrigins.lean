import HostProjectedGoalImage

/-! Read the exact source of a new local through the old store.
    Any other affected slot loses its fact. Reserving in a projection
    invalidates the Boolean destination alone. -/
namespace Makoto.S1.HostReserve.Projected.Post
open Schema Raw Full HostLive HostBox Controls
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g root : Func} {s t : Store} {i j k n fid depth r : Nat}
    {op : StmtKind} {o : Schema.Operand} {c : Config Window} {stack : Spine Window}
    {obs : Machine.Obs} {a : Request obs} {m z : HostBox.Memory obs} {d : HostBox.Change obs}
    {ids : List Nat} {hint : Option Nat} {args : List Full.Value} {oracle : Heap.Oracle}
    {v w : Full.Value} {src env : Lengths.Origin}

def localOrigin (op : StmtKind) : Lengths.Origin := fun i =>
  if i ∈ Calls.whole op then (Ranges.written op).bind Lengths.operand
  else if i ∈ Calls.touched op then none else some i

theorem localBack {u : Full.Change} (ok : Calls.inside f s op = .ok u) :
    Back s u.data (localOrigin op) := by
  intro i j fact
  unfold localOrigin at fact
  split at fact
  · rename_i over
    obtain ⟨o,copy,src⟩ := Option.bind_eq_some_iff.mp fact
    obtain ⟨v,t,read,write⟩ := Ranges.writes ok over copy
    rw [write,Lengths.sourceSlot src read]
  split at fact <;> try contradiction
  rename_i apart
  cases fact
  rw [(Calls.insideSame apart ok).2]

theorem plainBack (supported : Ranges.plain op = true) (ok : perform oracle p m op = .ok d) :
    Back m.host.calls.live.store d.data.host.calls.live.store (localOrigin op) := by
  have raw : simple m (Calls.perform p m.host.calls op) = .ok d := by
    cases op <;> try contradiction
    all_goals exact ok
  obtain ⟨_,ran,_,eq⟩ := source raw
  rw [eq]
  cases op <;> try contradiction
  all_goals
    simp only [Calls.perform,bindOk,mustOk,reqOk,pureOk] at ran
    obtain ⟨_,_,_,_,_,inside,rfl⟩ := ran
    exact localBack inside

def returnedBit : StmtKind → Lengths.Origin
  | .Call (some l) .. => kill l
  | _ => Lengths.clear

def origin (p : Schema.Program) (op : StmtKind) : Lengths.Origin :=
  if Ranges.plain op then localOrigin op
  else if HostReserve.marked p op && extra op then returnedBit op
  else Lengths.clear

theorem back (ok : perform oracle p m op = .ok d) :
    Back m.host.calls.live.store d.data.host.calls.live.store (origin p op) := by
  unfold origin
  split
  · exact plainBack ‹_› ok
  split
  · rename_i hit
    obtain ⟨marked,projected⟩ := Bool.and_eq_true_iff.mp hit
    rcases casesOf ok with old | ⟨r,x,id,ids,t,prep,_,write,rfl⟩
    · rw [prior marked projected] at old
      contradiction
    obtain ⟨rfl,_,access⟩ := prepared prep
    exact reserve access write
  intro i j none
  contradiction

#print axioms localBack
#print axioms plainBack
#print axioms back
end Makoto.S1.HostReserve.Projected.Post
