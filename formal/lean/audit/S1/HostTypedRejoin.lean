import HostTypedForkTransfer

/-! The successful spawn arm carries a task identity in a separate handle.
    Ordinary local storage records the result only at the consuming join.
    Preserve the retired child owners in front of the parent's prior list. -/
namespace Makoto.S1.Cooperative.Network.Typed.Rejoin
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8192

structure Handle where
  id : Nat
  slot : Nat

def aligned {C : Type} (cfg : Raw.Config C) (s : Calls.State) (tr : Spawn.Transfer) :=
  cfg.live.fid == s.live.fid && cfg.saved.map (·.fid) == s.saved.map (·.fid) &&
  s.live.fid == tr.parent.live.fid && s.saved.map (·.fid) == tr.parent.saved.map (·.fid)

def openSlot (f : Func) (s : Calls.State) (i : Nat) (ty : Schema.Ty) :=
  decide (f.params.length ≤ i) && !((Spawn.reserved s).contains i) &&
  ((f.locals[i]?).any fun d => !d.ghost && decide (d.ty = ty)) &&
  decide (s.live.store.locals[i]? = some Raw.Full.empty)

def handleSlots (f : Func) (s : Calls.State) (tr : Spawn.Transfer) (slot : Nat) :=
  f.effects.contains .Thread && slot != tr.dst &&
  openSlot f s tr.dst (.Option (.Task tr.fn.ret)) && openSlot f s slot (.Task tr.fn.ret)

def select {C : Type} (cur : Raw.Cursor C) (p : Schema.Program) (cfg : Raw.Config C)
    (s : Calls.State) (tr : Spawn.Transfer) (id : Nat) : Option Handle := do
  guard (decide (1 < id) && aligned cfg s tr && Calls.shape p s)
  let f ← p.fns[s.live.fid]?
  let .block block :: _ := cfg.live.stack | none
  let (stmt,_) ← cur.fetch block
  let .Switch (.Move src) [⟨.Bind 1 [some slot],_⟩,⟨.None,_⟩] := stmt.kind | none
  guard (src == tr.dst && handleSlots f s tr slot)
  return ⟨id,slot⟩

def signature (g : Func) (ty : Schema.Ty) : Bool :=
  match g.body,g.intrinsic,g.params,g.locals with
  | none,some (.Sync .TaskJoin),[⟨0,.Value⟩],[⟨_,.Task arg,false,false,_⟩] =>
    decide (arg = ty ∧ g.ret = ty) && g.effects == [.Thread] && !g.mayDiverge &&
      g.requires.isEmpty
  | _,_,_,_ => false

def destination {C : Type} (cur : Raw.Cursor C) (p : Schema.Program) (cfg : Raw.Config C)
    (s : Calls.State) (tr : Spawn.Transfer) (h : Handle) (id : Nat) : Option Nat := do
  guard (decide (1 < id) && h.id == id && aligned cfg s tr)
  let f ← p.fns[s.live.fid]?
  guard (handleSlots f s tr h.slot)
  let .block block :: _ := cfg.live.stack | none
  let (stmt,_) ← cur.fetch block
  let .Call (some dst) (.Fn j) [.Value (.Move src)] [] := stmt.kind | none
  let g ← p.fns[j]?
  guard (src == h.slot && dst != h.slot && dst != tr.dst &&
    signature g tr.fn.ret && openSlot f s dst tr.fn.ret)
  return dst

def agrees (p : Schema.Program) (s : Calls.State) (tr : Spawn.Transfer) (out : Calls.Good) :=
  Calls.shape p s && Static.bounded p 64 tr.fn.ret &&
  out.value.live && fits p false 64 tr.fn.ret out.value &&
  (Calls.engine.owned out.memory).isEmpty &&
  decide ((Calls.engine.books s).Perm (Calls.engine.books tr.parent)) &&
  decide ((out.value.owners ++ Calls.engine.gone out.memory).Perm
    (tr.args.flatMap Raw.Full.Value.owners)) &&
  decide (Calls.engine.books s ++ tr.args.flatMap Raw.Full.Value.owners).Nodup &&
  ((tr.args.flatMap Raw.Full.Value.owners).all fun k => !(Spawn.aliases s).contains k)

def write (s : Calls.State) (dst : Nat) (out : Calls.Good) : Calls.State :=
  Spawn.after {s with input := out.memory.input} {s.live.store with
    locals := s.live.store.locals.set dst out.value
    retired := Calls.engine.gone out.memory ++ s.live.store.retired}

def install {C : Type} (cur : Raw.Cursor C) (p : Schema.Program) (cfg : Raw.Config C)
    (s : Calls.State) (tr : Spawn.Transfer) (h : Handle) (id : Nat)
    (out : Calls.Good) : Option Calls.State := do
  let dst ← destination cur p cfg s tr h id
  guard (agrees p s tr out)
  return write s dst out

end Makoto.S1.Cooperative.Network.Typed.Rejoin
