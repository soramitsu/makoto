import HostTypedWorkerJoin

/-! Capture value arguments from the live activation at a spawn instruction.
    The task handle belongs to the scheduler. Its destination remains empty
    in this ordinary data store. Shared handles have their own rights rules
    and cannot be supplied here as ordinary owner-bearing values. -/
namespace Makoto.S1.Cooperative.Network.Typed.Spawn
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

structure Transfer where
  dst : Nat
  fid : Nat
  ops : List Schema.Operand
  fn : Func
  code : Raw.Block
  args : List Raw.Full.Value
  parent : Calls.State
  child : Store

def after (s : Calls.State) (t : Store) : Calls.State :=
  {s with live := {s.live with store := t}}

def aliases (s : Calls.State) : List Nat :=
  s.acts.flatMap fun a => Calls.shared a.views 0 a.store.locals

def reserved (s : Calls.State) :=
  s.live.views ++ s.live.back.map Prod.fst ++
    s.live.store.tickets.flatMap fun t => [t.root,t.dst]

def sourceType (p : Schema.Program) (f : Func) : Schema.Operand → Option Schema.Ty
  | .Const k => Static.constantType k
  | .Copy i => do
    let d ← f.locals[i]?
    guard (!d.ghost && Static.copies p d.ty)
    return d.ty
  | .Move i => do
    let d ← f.locals[i]?
    guard (!d.ghost && !Static.copies p d.ty)
    return d.ty

def compatible (p : Schema.Program) (s : Calls.State) (f g : Func) (dst : Nat)
    (ops : List Schema.Operand) : Bool :=
  (f.effects.contains .Thread && f.effects.contains .Alloc && g.effects.all f.effects.contains && g.intrinsic.isNone) &&
  Calls.declared p g &&
  decide (ops.mapM (sourceType p f) = some ((g.locals.take g.params.length).map (·.ty))) &&
  (dst :: ops.flatMap Calls.moved).all (fun i => !(reserved s).contains i) &&
  decide (dst ∉ ops.flatMap Calls.moved) &&
  decide (f.params.length ≤ dst) &&
  ((f.locals[dst]?).any fun d => !d.ghost && decide (d.ty = .Option (.Task g.ret))) &&
  decide (s.live.store.locals[dst]? = some Raw.Full.empty)

def capture (p : Schema.Program) (s : Calls.State) (dst fid : Nat)
    (ops : List Schema.Operand) : Option Transfer := do
  let f ← p.fns[s.live.fid]?
  let g ← p.fns[fid]?
  let body ← g.body
  guard (Calls.shape p s && decide (Calls.engine.books s).Nodup)
  guard (compatible p s f g dst ops)
  let (args,t) ← readAll s.live.store ops
  guard ((args.flatMap Raw.Full.Value.owners).all fun k => !(aliases s).contains k)
  let child ← Raw.Full.init p g args
  return ⟨dst,fid,ops,g,body,args,after s t,child⟩

def atSite {C : Type} (cur : Raw.Cursor C) (p : Schema.Program) (cfg : Raw.Config C)
    (s : Calls.State) : Option Transfer := do
  guard (cfg.live.fid = s.live.fid ∧ cfg.saved.map (·.fid) = s.saved.map (·.fid))
  let .block block :: _ := cfg.live.stack | none
  let (stmt,_) ← cur.fetch block
  let .Spawn dst fid ops := stmt.kind | none
  capture p s dst fid ops

end Makoto.S1.Cooperative.Network.Typed.Spawn
