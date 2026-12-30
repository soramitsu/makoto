import HostTypedRun
import HostReserveEngine

/-! The scheduler recognizes two sleep primitives and the monotonic
    millisecond clock. Each is also interpreted by the live host engine.
    An operation can cross this boundary only after the real host checker
    accepts the caller, operands, result slot and declaration. -/
namespace Makoto.S1.Cooperative.Network.Typed
open Schema Raw.Full HostLive
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable {C S U E : Type} {cur : Raw.Cursor C} {p : Schema.Program} {f g : Func}
    {eng : Raw.Full.Engine S U E} {m : Calls.State} {a : HostLive.Site} {x : Stmt}

/-- Locality ranges over all configurations. A singleton block makes its
    instruction test necessary for every cursor, as well as sufficient. -/
theorem localIff : Local cur eng p f ↔
    ∀ (x : Stmt) (s : S) (d : Raw.Full.Reply S U),
      eng.perform p f s x.kind = .ok d → Network.decode p x = .ordinary := by
  constructor
  · intro all stmt s d ok
    let code := cur.start [stmt]
    have view := cur.current code
    simp only [code,cur.init,Raw.uncons] at view
    obtain ⟨⟨y,next⟩,found,eq⟩ := Option.map_eq_some_iff.mp view
    have same : y = stmt := (Prod.mk.inj eq).1
    subst y
    let q : Raw.Config C := {live := {fid := 0,stack := [.block code]}}
    have hit : effectAt cur eng p f s q.live.stack = .ok d := by
      simp only [q,code,effectAt,found,ok]
    simpa only [command,q,code,found,Option.map_some,Option.getD_some] using all q s d hit
  · intro all q s d ok
    unfold command
    cases top : q.live.stack with
    | nil => rfl
    | cons k tail =>
      cases k with
      | loop => rfl
      | block code =>
        rw [top] at ok
        simp only [effectAt] at ok
        cases found : cur.fetch code with
        | none => simp [found]
        | some pair =>
          obtain ⟨stmt,next⟩ := pair
          rw [found] at ok
          simp only [found]
          exact all stmt s d ok

def timer : HostOp → Bool
  | .SteadyMs | .Sleep | .SleepUntil => true
  | _ => false

def NoTimers (p : Schema.Program) : Prop :=
  ∀ m k g a, Machine.check p m k = some (g,a) → timer a.op = false

private theorem checkedCommand (ok : Machine.check p m x.kind = some (g,a)) :
    Network.decode p x = .ordinary ↔ timer a.op = false := by
  have ready := prepared (Machine.checked ok).2.1
  obtain ⟨args,kind,_⟩ := ready.arguments
  obtain ⟨decl,idx,sig,_⟩ := ready.signature
  obtain ⟨tag,body⟩ := HostSignatures.bodyless sig
  simp only [Network.decode,kind,idx,tag,body]
  cases a.op <;> simp [timer]

private theorem heapCommand
    (marked : HostBox.marked p x.kind = true ∨ HostReserve.marked p x.kind = true) :
    Network.decode p x = .ordinary := by
  cases kind : x.kind <;> try simp [HostBox.marked,HostReserve.marked,kind] at marked
  case Call dst target args ghosts =>
    cases target with
    | Fn i =>
      cases found : p.fns[i]? with
      | none => simp [found] at marked
      | some decl =>
        simp only [found,Option.bind_some] at marked
        simp only [Network.decode,kind,found]
        cases tag : decl.intrinsic with
        | none => simp [tag] at marked
        | some op =>
          cases op <;> simp [tag] at marked
          cases decl.body <;> rfl

theorem host (cur : Raw.Cursor C) (obs : Machine.Obs) (f : Func) (clear : NoTimers p) :
    Local cur (Machine.engine obs) p f := by
  apply localIff.mpr
  intro stmt s d ok
  change Machine.perform p s stmt.kind = .ok d at ok
  unfold Machine.perform at ok
  split at ok
  · split at ok <;> try contradiction
    rename_i g a hit
    exact (checkedCommand hit).mpr (clear _ _ _ _ hit)
  · cases act : Calls.perform p s.calls stmt.kind with
    | error => rw [act] at ok; contradiction
    | ok next => exact localIff.mp (plain cur p f) stmt s.calls next act

theorem box (cur : Raw.Cursor C) (obs : Machine.Obs) (oracle : HostBox.Oracle)
    (f : Func) (clear : NoTimers p) : Local cur (HostBox.engine obs oracle) p f := by
  apply localIff.mpr
  intro stmt s d ok
  change HostBox.perform oracle p s stmt.kind = .ok d at ok
  unfold HostBox.perform at ok
  split at ok
  · exact heapCommand (.inl (by assumption))
  · cases act : Machine.perform p s.host stmt.kind with
    | error => rw [act] at ok; contradiction
    | ok next => exact localIff.mp (host cur obs f clear) stmt s.host next act

theorem reserve (cur : Raw.Cursor C) (obs : Machine.Obs) (oracle : HostBox.Oracle)
    (f : Func) (clear : NoTimers p) : Local cur (HostReserve.engine obs oracle) p f := by
  apply localIff.mpr
  intro stmt s d ok
  change HostReserve.perform oracle p s stmt.kind = .ok d at ok
  unfold HostReserve.perform at ok
  split at ok
  · exact heapCommand (.inr (by assumption))
  · exact localIff.mp (box cur obs oracle f clear) stmt s d ok

/-- Every checked host call can actually complete, for any observation
    function. Neither allocator can intercept the marked host operation. -/
private theorem witness {k : StmtKind} (obs : Machine.Obs)
    (ok : Machine.check p m k = some (g,a)) :
    ∃ s d, Machine.perform p (obs := obs) s k = .ok d ∧
      HostBox.marked p k = false ∧ HostReserve.marked p k = false := by
  obtain ⟨tape⟩ := Machine.possible obs
  obtain ⟨_,_,step⟩ := Machine.admitted ok tape (Effects.World.finite [])
  refine ⟨_,_,Machine.host ok step,?_⟩
  have ready := prepared (Machine.checked ok).2.1
  obtain ⟨args,rfl,_⟩ := ready.arguments
  obtain ⟨decl,idx,sig,_⟩ := ready.signature
  simp [HostBox.marked,HostReserve.marked,idx,(HostSignatures.bodyless sig).1]

variable {obs : Machine.Obs} {oracle : HostBox.Oracle}

theorem hostIff : Local cur (Machine.engine obs) p f ↔ NoTimers p := by
  refine ⟨fun law m k g a hit => ?_,host cur obs f⟩
  obtain ⟨s,d,ok,_⟩ := witness obs hit
  let stmt : Stmt := ⟨k,0,⟨0,0,0⟩⟩
  exact (checkedCommand (x := stmt) hit).mp (localIff.mp law stmt s d ok)

private theorem lifted {k : StmtKind} (obs : Machine.Obs) (oracle : HostBox.Oracle)
    (ok : Machine.check p m k = some (g,a)) :
    ∃ s : HostBox.Memory obs, ∃ d, HostBox.perform oracle p s k = .ok d ∧
      HostReserve.perform oracle p s k = .ok d := by
  obtain ⟨s,d,run,noBox,noReserve⟩ := witness obs ok
  refine ⟨⟨s,0,[]⟩,⟨⟨d.data,0,[]⟩,d.advice,d.result⟩,?_⟩
  simp [HostReserve.perform,HostBox.perform,noBox,noReserve,run,HostBox.ordinary]

theorem boxIff : Local cur (HostBox.engine obs oracle) p f ↔ NoTimers p := by
  refine ⟨fun law m k g a hit => ?_,box cur obs oracle f⟩
  obtain ⟨s,d,ok,_⟩ := lifted obs oracle hit
  let stmt : Stmt := ⟨k,0,⟨0,0,0⟩⟩
  exact (checkedCommand (x := stmt) hit).mp (localIff.mp law stmt s d ok)

theorem reserveIff : Local cur (HostReserve.engine obs oracle) p f ↔ NoTimers p := by
  refine ⟨fun law m k g a hit => ?_,reserve cur obs oracle f⟩
  obtain ⟨s,d,_,ok⟩ := lifted obs oracle hit
  let stmt : Stmt := ⟨k,0,⟨0,0,0⟩⟩
  exact (checkedCommand (x := stmt) hit).mp (localIff.mp law stmt s d ok)

#print axioms hostIff
#print axioms boxIff
#print axioms reserveIff
#print axioms localIff
#print axioms host
#print axioms box
#print axioms reserve
end Makoto.S1.Cooperative.Network.Typed
