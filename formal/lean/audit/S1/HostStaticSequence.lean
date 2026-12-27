import HostStaticLocal
import HostWP

/-! Static safety for a prefix that mixes ordinary local operations with
    host calls in any order. The conclusion uses the same driver, including
    its step accounting, reply tape and saved frames. The ordinary static
    rule permits a named language fault. -/
namespace Makoto.S1.HostLive.StaticSite
open Schema Raw Full
set_option autoImplicit false
set_option maxHeartbeats 5000000

def instruction (p : Schema.Program) (f : Func) (views : List Nat) (st : Static.St)
    (k : StmtKind) : Option Static.St :=
  if Machine.marked p k then advance p f views st k
  else if (Calls.touched k).all fun i => !views.contains i then Static.atomic p f st k
  else none

def sequence (p : Schema.Program) (f : Func) (views : List Nat) :
    List Stmt → Static.St → Option Static.St
  | [], st => some st
  | h::t, st => do
    let next ← instruction p f views st h.kind
    sequence p f views t next

variable {p : Schema.Program} {f root : Func} {views : List Nat} {st post : Static.St}
  {m : Calls.State} {k : StmtKind} {obs : Machine.Obs} {w : Effects.World}
  {C : Type} {cur : Raw.Cursor C} {c : Raw.Config C} {x next : C} {stack : Raw.Spine C}
  {b : Raw.Budget} {site : Nat} {sp : Schema.Span} {xs rest : Block}

theorem instructionSafe (closed : Static.Closed p f)
    (checked : instruction p f views st k = some post) (live : Frame p f views st m)
    (w : Effects.World) (rs : Machine.Tape obs) :
    Static.Safe (Machine.perform p ⟨m,w,rs⟩ k) fun d =>
      ∃ out u tape, d = {data := ⟨Machine.put m out,u,tape⟩} ∧ Frame p f views post (Machine.put m out) := by
  unfold instruction at checked
  split at checked
  · obtain ⟨out,u,done,model,_⟩ := progress checked live w rs
    rw [done]
    exact ⟨out,u,_,rfl,model⟩
  · split at checked <;> try contradiction
    rename_i quiet
    apply Static.Safe.weaken (localStep closed checked quiet live w rs)
    rintro ⟨data,adv,res⟩ ⟨rfl,rfl,out,eq,model⟩
    exact ⟨out,w,rs,by simp; exact eq,model⟩

theorem control (top : c.live.stack = .block x :: stack)
    (found : cur.fetch x = some (⟨k,site,sp⟩,next))
    (checked : instruction p f views st k = some post) (live : Frame p f views st m)
    (room : c.ticks < b.steps) :
    Raw.step cur p b {} c = ⟨.next,.running,Machine.after c next stack⟩ := by
  unfold instruction at checked
  split at checked
  · obtain ⟨_,ok,_⟩ := StaticSite.site checked live
    exact Machine.hostControl top found ok room
  · split at checked <;> try contradiction
    have plan : Raw.plan p {} ⟨k,site,sp⟩ = .next := by cases k <;> first | rfl | contradiction
    have enough : ¬ c.ticks + 1 > b.steps := by omega
    simp only [Raw.step,top,Raw.dispatch,found,Raw.fetch,Bool.and_false,
      Bool.false_eq_true,if_false,enough,plan]
    rfl

def SafeResult (Q : Machine.Goal C) : Machine.Result C obs → Prop
  | .success out => Q out.state out.memory.calls out.memory.world out.value
  | .rejected e _ _ => Static.Named e

private theorem before {Q : Machine.Goal C} (d : Machine.Change obs) (r : Machine.Result C obs) :
    SafeResult Q (r.before d) ↔ SafeResult Q r := by cases r <;> rfl

/-- Neither a malformed transition, an invalid store nor a budget failure
    can come from the checked prefix. The continuation may rely on its
    computed frame and the original activation and saved callers. -/
theorem sequenceSafe {Q : Machine.Goal C} {fuel : Nat}
    (top : c.live.stack = .block x :: stack)
    (code : cur.rest x = xs ++ rest)
    (closed : Static.Closed p f)
    (checked : sequence p f views xs st = some post)
    (live : Frame p f views st m) (room : c.ticks + xs.length ≤ b.steps)
    (later : ∀ (d : Raw.Config C) y out u (tape : Machine.Tape obs), d.live.stack = .block y :: stack →
      cur.rest y = rest → d.ticks = c.ticks + xs.length → d.saved = c.saved →
      d.live.fid = c.live.fid → d.live.unlock = c.live.unlock →
      Frame p f views post (Machine.put m out) →
      SafeResult Q (drive cur (Machine.engine obs) p root b fuel d ⟨Machine.put m out,u,tape⟩))
    (rs : Machine.Tape obs) :
    SafeResult Q (drive cur (Machine.engine obs) p root b (fuel+xs.length) c ⟨m,w,rs⟩) := by
  induction xs generalizing c x m w st rs with
  | nil =>
    cases checked
    exact later c x m.live.store w rs top code rfl rfl rfl rfl live
  | cons h xs ih =>
    obtain ⟨kind,j,span⟩ := h
    have current := cur.current x
    rw [code,List.cons_append,uncons] at current
    obtain ⟨⟨head,y⟩,fetch,eq⟩ := Option.map_eq_some_iff.mp current
    obtain ⟨rfl,tail⟩ := Prod.mk.inj eq
    simp only [sequence,Option.bind_eq_bind,Option.bind_eq_some_iff] at checked
    obtain ⟨st',first,more⟩ := checked
    rw [List.length_cons] at room ⊢
    have space : c.ticks < b.steps := by omega
    have enough : spent cur b c = false := by simp [spent,top,fetch,space]
    have ctrl := control top fetch first live space
    have safe := instructionSafe closed first live w rs
    have effect : effectAt cur (Machine.engine obs) p root ⟨m,w,rs⟩ c.live.stack =
        Machine.perform p ⟨m,w,rs⟩ kind := by rw [top,effectAt,fetch]; rfl
    rw [← Nat.add_assoc,drive]
    simp only [enough,Bool.false_eq_true,if_false,effect]
    cases ran : Machine.perform p ⟨m,w,rs⟩ kind with
    | error e =>
      rw [ran] at safe
      exact safe
    | ok d =>
      rw [ran] at safe
      unfold Static.Safe at safe
      obtain ⟨out,u,tape,rfl,new⟩ := safe
      have shape : (Machine.engine obs).shape p root ⟨Machine.put m out,u,tape⟩ = true := new.shape
      simp only [shape,if_true,ctrl,before]
      apply ih (x := y) (st := st') rfl tail more new _ _ tape
      · simp only [Machine.after]; omega
      · intro d z t v input stack' rest' ticks saved fid unlock final
        apply later d z t v input stack' rest' _ saved fid unlock final
        simp only [Machine.after] at ticks
        simp only [List.length_cons]
        omega

#print axioms instructionSafe
#print axioms control
#print axioms sequenceSafe
end Makoto.S1.HostLive.StaticSite
