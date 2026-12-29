import HostCellPrefixOps

/-! Inspect the paths taken by a newline-free prefix, including the
    false short-circuit arm and the final zero return. The two unused
    true arms remain arbitrary. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Nested.After.Minimum.Prefix
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
open WorkerTurn (Mem)
open EchoReceive (put numberLive numberFree copy bitLive bitFree)
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8192

structure Layout where
  base : Frame.Shape
  s7 : Span
  s8 : Span
  s9 : Span
  s10 : Span
  s11 : Span
  hit : Raw.Block
  s14 : Span
  s15 : Span
  s16 : Span
  s17 : Span
  s18 : Span
  full : Raw.Block
  s20 : Span

def Layout.no (h : Layout) : Raw.Block :=
  [⟨.Let 5 (.Use (.Const (.Bool false))),7,h.s7⟩]

def Layout.body (h : Layout) : Raw.Block :=
  [⟨boundOp,8,h.s8⟩,⟨.Let 8 loadByte,9,h.s9⟩,⟨.Let 9 newline,10,h.s10⟩,
   ⟨.If (.Copy 9) h.hit [],11,h.s11⟩,⟨.Let 11 move,14,h.s14⟩,
   ⟨.Let 12 addOne,15,h.s15⟩,⟨Prefix.assign,16,h.s16⟩]

def Layout.rest (h : Layout) : Raw.Block :=
  [⟨.Let 13 finalEq,17,h.s17⟩,⟨.If (.Copy 13) h.full [],18,h.s18⟩,
   ⟨.Return (some (.Const (.Int "0" .Usize))),20,h.s20⟩]

def Layout.frame (h : Layout) : Frame.Shape :=
  {h.base with no := h.no,body := h.body,rest := h.rest}

def layout (h : Frame.Shape) : Option Layout :=
  match h.no,h.body,h.rest with
  | [⟨.Let 5 (.Use (.Const (.Bool false))),7,s7⟩],
    [⟨.BoundsCheck 7 (.Copy 2) ⟨0,[]⟩,8,s8⟩,⟨.Let 8 (.Load ⟨0,[.Index 7]⟩),9,s9⟩,
     ⟨.Let 9 (.Binary .Eq (.Copy 8) (.Const (.Int "10" .U8))),10,s10⟩,
     ⟨.If (.Copy 9) hit [],11,s11⟩,⟨.Let 11 (.Load ⟨2,[]⟩),14,s14⟩,
     ⟨.Let 12 (.Binary .Add (.Copy 11) (.Const (.Int "1" .Usize))),15,s15⟩,
     ⟨.Assign ⟨2,[]⟩ (.Copy 12),16,s16⟩],
    [⟨.Let 13 (.Binary .Eq (.Copy 2) (.Copy 1)),17,s17⟩,⟨.If (.Copy 13) full [],18,s18⟩,
     ⟨.Return (some (.Const (.Int "0" .Usize))),20,s20⟩] =>
    some ⟨h,s7,s8,s9,s10,s11,hit,s14,s15,s16,s17,s18,full,s20⟩
  | _,_,_ => none

def inspect (p : Schema.Program) : Bool := p.fns[20]?.any fun f =>
  decide (14 ≤ f.locals.length) && Raw.Full.checked f 7 && Calls.writable f 2 &&
    ((f.body.bind Frame.shape).bind layout).isSome

theorem readback {a : Frame.Shape} {h : Layout} (passed : layout a = some h) :
    a = h.frame := by
  unfold layout at passed
  split at passed <;> try contradiction
  rename_i no body rest
  cases passed
  cases a
  cases no
  cases body
  cases rest
  rfl

#print axioms readback
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Nested.After.Minimum.Prefix
