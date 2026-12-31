import HostProjectedCalleePop

/-! Compose projected slot propagation and the call stack rule.
    Unknown operations erase facts, so omitted effects cannot supply a
    false origin or an invented return destination. -/
namespace Makoto.S1.HostReserve.Projected.Callee
open Schema Raw Full HostLive HostBox Controls
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g root : Func} {s t u : Store} {i j k n fid depth r : Nat}
    {op : StmtKind} {o : Schema.Operand} {q : Schema.Place} {c : Config Window}
    {obs : Machine.Obs} {a : Request obs} {m z : HostBox.Memory obs} {d : HostBox.Change obs}
    {ids : List Nat} {hint : Option Nat} {args : List Full.Value} {oracle : Heap.Oracle}
    {v w : Full.Value} {env nextEnv : Lengths.Origin} {stack : Spine Window}

variable {st : Stack}

def SameFrames (m z : HostBox.Memory obs) : Prop :=
  z.host.calls.live.back = m.host.calls.live.back ∧
  z.host.calls.live.dst = m.host.calls.live.dst ∧ z.host.calls.saved = m.host.calls.saved

theorem plainFrames (plain : Ranges.plain op = true)
    (ok : perform oracle p m op = .ok d) : SameFrames m d.data := by
  have raw : simple m (Calls.perform p m.host.calls op) = .ok d := by
    cases op <;> try contradiction
    all_goals exact ok
  obtain ⟨_,ran,_,eq⟩ := source raw
  unfold SameFrames
  rw [eq]
  cases op <;> try contradiction
  all_goals
    simp only [Calls.perform,bindOk,mustOk,reqOk,pureOk] at ran
    obtain ⟨_,_,_,_,_,_,rfl⟩ := ran
    exact ⟨rfl,rfl,rfl⟩

def localOp (p : Schema.Program) (op : StmtKind) : Bool :=
  Ranges.plain op || (HostReserve.marked p op && extra op)

theorem fixed (plain : localOp p op = true) (ok : perform oracle p m op = .ok d) :
    SameFrames m d.data := by
  rcases Bool.or_eq_true_iff.mp plain with old | new
  · exact plainFrames old ok
  obtain ⟨marked,extra⟩ := Bool.and_eq_true_iff.mp new
  rcases casesOf ok with bad | ⟨_,_,_,_,_,_,_,_,rfl⟩
  · rw [prior marked extra] at bad
    contradiction
  exact ⟨rfl,rfl,rfl⟩

def action (p : Schema.Program) (st : Stack) (op : StmtKind) : Stack :=
  if localOp p op then {st with active := Post.pull st.active (Post.origin p op)}
  else match op with
  | .Call dst (.Fn j) xs _ =>
    match p.fns[j]? with
    | some g => if g.intrinsic.isNone && g.body.isSome then push st dst xs else clear
    | none => clear
  | .Return arg => pop st arg
  | _ => clear

theorem kept (held : Valid args m.host.calls st) (ok : perform oracle p m op = .ok d) :
    Valid args d.data.host.calls (action p st op) := by
  unfold action
  split
  · rename_i localAt
    obtain ⟨back,dst,saved⟩ := fixed localAt ok
    exact ⟨Post.transfer held.1 (Post.back ok),by
      rw [back,dst,saved]; exact held.2⟩
  split
  · split
    · rename_i g idx
      split
      · rename_i checked
        simp only [Bool.and_eq_true,Option.isNone_iff_eq_none,Option.isSome_iff_exists] at checked
        obtain ⟨plain,_,body⟩ := checked
        exact entered held idx body plain ok
      exact erased _ _
    exact erased _ _
  · exact resumed held ok
  exact erased _ _

#print axioms plainFrames
#print axioms fixed
#print axioms kept
end Makoto.S1.HostReserve.Projected.Callee
