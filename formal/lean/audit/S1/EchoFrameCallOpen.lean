import EchoFrameCallInput

/-! Real call opening for the shared prefix, and for the whole buffer
    with a temporarily moved SendProgress. No host reply is consumed. -/
namespace Makoto.S1.Raw.Full.Goal.EchoFrameCall
open Schema HostLive
open EchoReceive (Free put putOther Caller Trace copy)
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {m : Calls.State} {s t : Store}
  {fd : Int} {xs : List Int} {u k i : Nat} {v : Full.Value} {obs : Machine.Obs}
  {rs : Machine.Tape obs} {w : Effects.World}

open HostLive.StaticFlow

def frameArgs : List Schema.Arg :=
  [.Shared loan,.Value (.Const (.Int "4096" .Usize))]
def sendArgs : List Schema.Arg :=
  [.Value (.Copy 0),.Shared ⟨4,[]⟩,.Value (.Copy 23),.Mut ⟨26,[]⟩]
def frameOp : StmtKind := .Call (some 22) (.Fn 20) frameArgs []
def sendOp : StmtKind := .Call (some 27) (.Fn 5) sendArgs []

def descend (m : Calls.State) (t : Store) (g : Func) (i dst : Nat) (vs : List Full.Value)
    (views : List Nat) (back : Calls.Targets) : Calls.State :=
  ⟨⟨i,⟨vs ++ List.replicate (g.locals.length - vs.length) empty,[],[]⟩,views,back,some dst⟩,
    m.input,{m.live with store := t} :: m.saved,m.room-1⟩

def toFrame (m : Calls.State) (s : Store) (g : Func) (xs : List Int) (u : Nat) :=
  descend m s g 20 22 (EchoFrameInput.args (xs.take u) 4096) [0] []

def toSend (m : Calls.State) (s : Store) (g : Func) (fd : Int) (xs : List Int) (k : Nat) :=
  descend m (put s 26 empty) g 5 27 (EchoSend.args fd xs k) [1] [(3,some ⟨26,[]⟩)]

private local instance : DecidableEq Schema.Param := fun a b => by
  cases a
  cases b
  simp only [Schema.Param.mk.injEq]
  infer_instance

def frameOK (p : Schema.Program) (g : Func) :=
  g.intrinsic.isNone && Calls.signature g && Calls.elems p g 0 &&
    decide (g.params = [⟨0,.Ref⟩,⟨1,.Value⟩])
def sendOK (p : Schema.Program) (g : Func) :=
  g.intrinsic.isNone && Calls.signature g && Calls.elems p g 1 && !Calls.elems p g 3 &&
    decide (g.params = [⟨0,.Value⟩,⟨1,.Ref⟩,⟨2,.Value⟩,⟨3,.RefMut⟩])

theorem openCall {dst : Nat} {args : List Schema.Arg} {vs : List Full.Value}
    {looks : Calls.Loans} {back : Calls.Targets}
    (who : Caller p f m) (room : 0 < m.room)
    (fn : p.fns[i]? = some g) (ordinary : g.intrinsic = none) (sig : Calls.signature g = true)
    (lend : Calls.lend p (Calls.elems p g) s 0 g.params args = some (vs,looks,back,t))
    (stable : Calls.steady (Calls.elems p g) t vs looks = true) :
    Machine.perform p ⟨Machine.put m s,w,rs⟩ (.Call (some dst) (.Fn i) args []) =
    .ok {data := ⟨descend m t g i dst vs (looks.map (·.1)) back,w,rs⟩} := by
  have body : g.body.isSome = true := by
    simp only [Calls.signature,Bool.and_eq_true] at sig
    exact sig.1
  have noHeap : Calls.opOf g = none := by
    cases h : g.body <;> simp [Calls.opOf,ordinary,h]
  have noOut : Calls.output g (some dst) args [] = none := by simp [Calls.output,body]
  have noRead : Calls.readTarget g (some dst) args [] = false := by simp [Calls.readTarget,body]
  simp [Machine.perform,Machine.marked,fn,ordinary,Machine.ordinary,Machine.put,Calls.perform,
    who.active,who.fn,who.views,Calls.reach,noHeap,noOut,noRead,Calls.call,sig,lend,stable,
    room,must,require,bind,Except.bind,pure,Except.pure,descend]

theorem frameStep (who : Caller p f m) (room : 0 < m.room)
    (fn : p.fns[20]? = some g) (ok : frameOK p g = true)
    (read : Full.view s loan true = some (EchoParse.input (xs.take u))) :
    Machine.perform p ⟨Machine.put m s,w,rs⟩ frameOp =
      .ok {data := ⟨toFrame m s g xs u,w,rs⟩} := by
  simp only [frameOK,Bool.and_eq_true,Option.isNone_iff_eq_none,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨ordinary,sig⟩,slice⟩,params⟩ := ok
  have c : readOperand s (.Const (.Int "4096" .Usize)) = some (number 4096 .Usize,s) := by cbv
  refine openCall (looks := [(0,some loan)]) (vs := EchoFrameInput.args (xs.take u) 4096)
    (back := []) (t := s) who room fn ordinary sig ?_ ?_
  · simp [frameArgs,params,Calls.lend,Calls.pass,slice,read,c,EchoFrameInput.args]
  · simp [Calls.steady,slice,read,EchoFrameInput.args]

theorem freshLive : EchoSend.fresh.live = true := by simp [EchoSend.fresh,Full.Value.live,Full.Value.every,filled,EchoReceive.numberLive]
theorem freshFree : EchoSend.fresh.owners = [] := by simp [EchoSend.fresh,Full.Value.owners,Full.Kind.owns,number]
theorem holeFree : (Full.empty).owners = [] := by simp [Full.empty,Full.Value.owners,Full.Kind.owns]

theorem sendStep (who : Caller p f m) (room : 0 < m.room)
    (fn : p.fns[5]? = some g) (ok : sendOK p g = true)
    (h : Clear s) (conn : s.locals[0]? = some (number fd .I64))
    (arr : s.locals[4]? = some (EchoParse.input xs))
    (count : s.locals[23]? = some (number k .Usize))
    (progress : s.locals[26]? = some EchoSend.fresh) :
    Machine.perform p ⟨Machine.put m s,w,rs⟩ sendOp =
      .ok {data := ⟨toSend m s g fd xs k,w,rs⟩} := by
  simp only [sendOK,Bool.and_eq_true,Option.isNone_iff_eq_none,Bool.not_eq_true',decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨ordinary,sig⟩,slice⟩,record⟩,params⟩ := ok
  have mv : Full.take s ⟨26,[]⟩ false = some (EchoSend.fresh, put s 26 empty) := by
    have inside : 26 < s.locals.length := Nat.lt_trans (by decide) h.capacity
    simp only [Full.take,Full.partly,Full.cut,locate,resolve,progress]
    simp [Full.get,freshLive,guard,Full.patch,Store.replace,inside,put]
  have after : (put s 26 empty).locals[4]? = some (EchoParse.input xs) :=
    (putOther (by decide)).trans arr
  refine openCall (looks := [(1,some ⟨4,[]⟩)]) (vs := EchoSend.args fd xs k)
    (back := [(3,some ⟨26,[]⟩)]) (t := put s 26 empty) who room fn ordinary sig ?_ ?_
  · simp [sendArgs,params,Calls.lend,Calls.pass,slice,record,whole arr,mv,EchoSend.args,
      copy conn (EchoReceive.numberLive ..) (EchoReceive.numberFree ..),
      copy count (EchoReceive.numberLive ..) (EchoReceive.numberFree ..)]
  · simp [Calls.steady,slice,whole after,EchoSend.args]

theorem frameResume (who : Caller p f m) (h : Clear s) (k : Nat) :
    Calls.resume {m.live with store := s} (some 22) [] (number k .Usize) =
      some (put s 22 (number k .Usize)) := by
  simp [Calls.resume,Calls.restore,Calls.result,who.views,guard,
    h.set (by decide : 22 ≤ 32) (EchoReceive.numberLive ..)]

def restored (s : Store) (v : Full.Value) (sent : Nat) :=
  put (put (put s 26 empty) 26 v) 27 (number sent .Usize)

theorem sendResume (who : Caller p f m) (h : Clear s) (live : v.live = true)
    (owner : v.owners = []) (sent : Nat) :
    Calls.resume {m.live with store := put s 26 empty} (some 27) [(some ⟨26,[]⟩,v)]
      (number sent .Usize) = some (restored s v sent) := by
  have openSlot := h.write 26 holeFree
  have none : rowAt (put s 26 empty) ⟨26,[]⟩ = Option.none := by
    simp [rowAt,Full.cut,locate,resolve,Full.get,h.atSlot (by decide : 26 ≤ 32) empty,
      Full.empty,Full.Value.kind,Full.Kind.row,guard]
  simp [Calls.resume,Calls.restore,Calls.result,who.views,guard,Full.give,none,restored,
    openSlot.set (by decide : 26 ≤ 32) live,
    (openSlot.write 26 owner).set (by decide : 27 ≤ 32) (EchoReceive.numberLive ..)]

end Makoto.S1.Raw.Full.Goal.EchoFrameCall
