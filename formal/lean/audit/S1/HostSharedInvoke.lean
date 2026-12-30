import HostSharedBody
import HostTlsJoin

/-! The entry chooses between a by-value call and a call that also
    lends a subrange. Both must return without an exclusive write. -/
namespace Makoto.S1.HostLive.StaticFlow.Sequence.Shared
open Schema Raw Full Goal Machine.VC
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

variable [Meaning] {p : Schema.Program} {slots : List Nat} {i j H N : Nat}
  {f g entry : Func} {b : Raw.Budget} {root : Origin} {obs : Machine.Obs}
  {w : Effects.World} {code body : Block} {args : List Full.Value}
  {I J : Continue Window} {Q : Machine.Goal Window} {views : List Nat}

def ReadOnly (p : Schema.Program) (g f : Func) (args : List Full.Value)
    (xs : List Arg) (views : List Nat) (s : Store) (dst : Nat) (code : Block)
    (R : Store → Prop) :=
  ∀ vs looks back t, Calls.lend p (Calls.elems p g) s 0 g.params xs = some (vs,looks,back,t) →
    Full.typed p g (Goal.loaded g vs) = true →
    looks.map (·.1) = views ∧ back = [] ∧ t = s ∧ Static.Admissible p g vs ∧ Goal.Requires p g vs ∧
    ∀ v r u, Static.Has p false g.ret v → Goal.Promises p g vs r v →
      Goal.Delivered back t r (some dst) v u → Full.typed p f u = true →
      Wrapper.Pending p f args code u R

theorem invoke {c : Raw.Config Window} {m : Calls.State} {x next : Window} {xs : List Arg}
    {spine : Raw.Spine Window} {dst site : Nat} {span : Schema.Span} {R : Store → Prop}
    (selected : selection p slots = true) (idx : p.fns[m.live.fid]? = some f)
    (fn : p.fns[j]? = some g) (ordinary : g.intrinsic = none) (block : g.body = some body)
    (start : Start p j g body views N H I J) (inv : Inv slots.contains root p b c m)
    (top : c.live.stack = .block x :: spine)
    (found : machine.fetch x = some (⟨.Call (some dst) (.Fn j) xs [],site,span⟩,next))
    (given : ReadOnly p g f args xs views m.live.store dst code R)
    (enough : c.ticks+1+N ≤ H)
    (fresh : spent machine b c = false) (rs : Machine.Tape obs)
    (resume : ∀ u k world, k ≤ c.ticks+1+N → Wrapper.Pending p f args code u R →
      I ⟨{c.live with stack := .block next :: spine, waited := false},c.saved,k⟩
        {m with live := {m.live with store := u}} world) :
    localGoal p b Q J c
      (effectAt machine (Machine.engine obs) p entry ⟨m,w,rs⟩ c.live.stack) := by
  apply mutableEnter selected inv fn ordinary block top found fresh rs
  intro vs looks back store space lent typed
  obtain ⟨shared,rfl,rfl,legal,pre,delivered⟩ := given vs looks back store lent typed
  let t : Suspended :=
    ⟨{c.live with stack := .block next :: spine, waited := false},c.saved,m.live,m.saved,
      dst,m.input,m.room-1,c.ticks+1+N,vs,looks.map (·.1)⟩
  apply start t (c.ticks+1) (Nat.le_refl _) enough _ shared legal pre
  intro v r u value post sent shaped world k time
  have restored : m.room-1+1 = m.room := Nat.sub_add_cancel space
  change Calls.shape p ⟨{m.live with store := u},m.input,m.saved,m.room-1+1⟩ = true at shaped
  change I ⟨_,_,k⟩ ⟨{m.live with store := u},m.input,m.saved,m.room-1+1⟩ world
  rw [restored] at shaped ⊢
  have caller := Goal.actTyped (S := {m with live := {m.live with store := u}}) shaped idx
  exact resume u k world time (delivered v r u value post sent caller)

/-- The call step needs the signature and body, independently of
    how the callee's own contract is proved. -/
structure RangeTarget (p : Schema.Program) (g : Func) (body : Block) : Prop where
  fn : p.fns[7]? = some g
  ordinary : g.intrinsic = none
  bodyAt : g.body = some body
  params : g.params = [⟨0,.Value⟩,⟨1,.Value⟩,⟨2,.Ref⟩]
  socket : ∃ d, g.locals[0]? = some d ∧ d.ty = .Int .I64
  mode : ∃ d, g.locals[1]? = some d ∧ d.ty = .Int .U8
  slice : ∃ d, g.locals[2]? = some d ∧ d.ty = .Slice (.Int .U8)

structure ValueTarget (p : Schema.Program) (g : Func) (body : Block) : Prop where
  fn : p.fns[8]? = some g
  ordinary : g.intrinsic = none
  bodyAt : g.body = some body
  params : g.params = [⟨0,.Value⟩]
  mode : ∃ d, g.locals[0]? = some d ∧ d.ty = .Int .U8

variable {s : Store} {dst site : Nat} {sp : Schema.Span} {R : Store → Prop}

theorem upgrade {fd mode l a z : Nat} (seven : RangeTarget p g body)
    (left : Wrapper.Pending p f args
      (⟨.Call (some dst) (.Fn 7)
        [.Value (.Copy fd),.Value (.Copy mode),.Shared ⟨l,[.Range a z]⟩] [],site,sp⟩::code) s R) :
    ReadOnly p g f args [.Value (.Copy fd),.Value (.Copy mode),.Shared ⟨l,[.Range a z]⟩]
      [2] s dst code R := by
  intro vs looks back t lent typed
  obtain ⟨shared,empty,same⟩ := upgradeLoans seven.params lent
  exact ⟨by rw [shared]; rfl,empty,same,
    upgradeAdmissible seven.params seven.socket seven.mode seven.slice lent typed,
    Wrapper.upgradeCall left seven.fn seven.ordinary seven.params seven.socket seven.mode seven.slice lent⟩

theorem serve {mode : Nat} (eight : ValueTarget p g body)
    (left : Wrapper.Pending p f args
      (⟨.Call (some dst) (.Fn 8) [.Value (.Copy mode)] [],site,sp⟩::code) s R) :
    ReadOnly p g f args [.Value (.Copy mode)] [] s dst code R := by
  intro vs looks back t lent typed
  obtain ⟨shared,empty,same⟩ := serveLoans eight.params lent
  obtain ⟨pre,delivered⟩ := Wrapper.standardCall left eight.fn eight.ordinary rfl lent
  refine ⟨by rw [shared]; rfl,empty,same,serveAdmissible eight.params eight.mode lent typed,pre,?_⟩
  intro v r u has post sent live
  have none : ∀ k, Goal.exclusive g k = true → False := by
    intro k ex
    obtain ⟨q,at',mode⟩ := (Option.any_eq_true ..).mp ex
    have mem := List.mem_of_getElem? at'
    simp [eight.params] at mem
    subst q
    contradiction
  exact delivered v r u has (fun k _ ex => (none k ex).elim)
    (fun k _ _ ex => (none k ex).elim) post sent live

#print axioms invoke
#print axioms upgrade
#print axioms serve
end Makoto.S1.HostLive.StaticFlow.Sequence.Shared
