namespace Norito.Release.ShaEntry
open Norito.Native.Flow Norito.Release.Bounds Norito.Native.ShaStream

/- Decode CBZ, the setup instructions preserving the tested register, the move
   into the callee-saved byte counter and the B over the first decrement. -/
def setup (pc entry leave counter : Nat) (ws : List Nat) : Option Nat := do
  let init := ws.takeWhile (fun w => w &&& 0xff000000 != 0xb4000000)
  let cbz :: rest := ws.drop init.length | none
  let src := cbz % 32
  guard (cbz &&& 0xff000000 == 0xb4000000 && src != 31)
  guard ((← target (pc+4*init.length) (bits cbz 5 19) 19) == leave)
  -- The prefix updater copies X2 into a preserved register before cloning the
  -- context. The intervening integer loads and MOV must preserve both values.
  let copied ← match init with
    | [] => pure src
    | mv :: body => do
      let dst := mv%32
      guard (src != dst && dst != 31 && mv == (0xaa0003e0 ||| (src <<< 16) ||| dst))
      guard (body.all (fun w =>
        let integer := w &&& 0xffe0ffe0 == 0xaa0003e0 || w &&& 0xffc00000 == 0xf9400000
        let vector := w &&& 0xffe00c00 == 0x3cc00000 || w &&& 0xffc00000 == 0xad000000
        vector || (integer && w%32 != src && w%32 != dst)))
      pure dst
  let jump :: move :: earlier := rest.reverse | none
  let safe := fun (w : Nat) =>
    let ordinary := [0xd2800008,0x52800288,0x924016c8,0x92401ac8,0x92401aa8].contains w ||
      ([0x91000000,0xd1000000].contains (w &&& 0xffc00000) &&
       [29,31].contains (bits w 5 5) && w%32 != 31)
    ordinary && w%32 != src && w%32 != copied
  guard (earlier.all safe)
  guard (move == (0xaa0003e0 ||| (copied <<< 16) ||| counter))
  guard (jump >>> 26 == 5 && (← target (pc+4*(ws.length-1)) (jump%2^26) 26) == entry)
  return ws.length

inductive Event where
  | op (transfer : Transfer)
  | bytes (resume : Nat)
  deriving DecidableEq

/-- Both outer branches are admitted. A phase charges its decoded header and
    the linked compressor. A normal BL can resume only with a corresponding
    callee termination proof at its actual target and cost. -/
inductive Finishes (atPC : Nat → Option Event) (callee : Nat → Nat → Prop)
    (phase : Nat → Prop) : Nat → Nat → Prop where
  | ret {pc} (h : atPC pc = some (.op .ret)) : Finishes atPC callee phase pc 1
  | stop {pc} (h : atPC pc = some (.op .abort)) : Finishes atPC callee phase pc 1
  | go {pc dst tail bound} (h : atPC pc = some (.op (.go dst)))
      (next : Finishes atPC callee phase dst tail) (fits : 1+tail ≤ bound) :
      Finishes atPC callee phase pc bound
  | choose {pc a b left right bound} (h : atPC pc = some (.op (.choose a b)))
      (l : Finishes atPC callee phase a left) (lf : 1+left ≤ bound)
      (r : Finishes atPC callee phase b right) (rf : 1+right ≤ bound) :
      Finishes atPC callee phase pc bound
  | call {pc dst resume tail cost bound} (h : atPC pc = some (.op (.call dst resume)))
      (returns : callee dst cost) (next : Finishes atPC callee phase resume tail)
      (fits : 1+cost+tail ≤ bound) : Finishes atPC callee phase pc bound
  | bytes {pc resume tail cost bound} (h : atPC pc = some (.bytes resume))
      (leaves : phase cost) (next : Finishes atPC callee phase resume tail)
      (fits : cost+tail ≤ bound) : Finishes atPC callee phase pc bound
end Norito.Release.ShaEntry
