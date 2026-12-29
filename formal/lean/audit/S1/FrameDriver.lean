import audit.NativeProof.RuntimeRefinement
import FrameTransfer

/-! Successful steps of the contract-disabled fragment of `run_frames`.
    A block carries its unconsumed suffix. A frame carries the pending
    destination and arguments so that a return can restore its caller.
    Slots, primitive operations and argument transport use the projections
    checked by the frame audit. Depth and steps count upwards as in Rust. -/
namespace NativeProof.Frames
open CoreExec RuntimeControl RuntimeTrace RuntimeFrame RuntimeMachine TypeErasure
set_option maxHeartbeats 800000

inductive Cont where
  | block (code : List TStmt)
  | top (head : List TStmt) (cond : TOp) (body : List TStmt)
  | head (head : List TStmt) (cond : TOp) (body : List TStmt)
  | body (head : List TStmt) (cond : TOp) (body : List TStmt)

structure Caller where
  slots : Slots
  conts : List Cont
  dst : Nat
  args : List TArg

inductive State where
  | live (steps : Nat) (stack : List Caller) (slots : Slots) (code : List Cont)
  | done (steps : Nat) (stack : List Caller) (slots : Slots) (value : Value)

/-- A single source statement with no change to the continuation stack. -/
inductive Local : TStmt → Slots → Slots → Prop where
  | letv (value : RuntimeEval.eval s e = some v) (dest : put s d v.val = some t) :
      Local (.letv d e) s t
  | assign (observed : o.typed (read s) = some v) (to : writeAt s place v = some t) :
      Local (.assign place o) s t
  | bounds {i : Nat} (observed : o.typed (read s) = some (.number tag i))
      (base : atPlace s place = some (.words ns)) (to : storeBounds s d i ns.length = some t) :
      Local (.bounds d o place) s t

inductive Step (p : Program) (steps depth : Nat) : State → State → Prop where
  | pop :
      Step p steps depth (.live n stack s (.block [] :: k)) (.live n stack s k)
  | update (paid : RuntimeEntry.step n steps = some m) (ran : Local a s t) :
      Step p steps depth (.live n stack s (.block (a :: rest) :: k))
        (.live m stack t (.block rest :: k))
  | branch (paid : RuntimeEntry.step n steps = some m)
      (test : o.typed (read s) = some (.flag b)) :
      Step p steps depth (.live n stack s (.block (.branch o yes no :: rest) :: k))
        (.live m stack s (.block (if b then yes else no) :: .block rest :: k))
  | loop (paid : RuntimeEntry.step n steps = some m) :
      Step p steps depth (.live n stack s (.block (.loop h o b :: rest) :: k))
        (.live m stack s (.top h o b :: .block rest :: k))
  | top (paid : RuntimeEntry.step n steps = some m) :
      Step p steps depth (.live n stack s (.top h o b :: k))
        (.live m stack s (.block h :: .head h o b :: k))
  | stop (test : o.typed (read s) = some (.flag false)) :
      Step p steps depth (.live n stack s (.head h o b :: k)) (.live n stack s k)
  | again (test : o.typed (read s) = some (.flag true)) :
      Step p steps depth (.live n stack s (.head h o b :: k))
        (.live n stack s (.block b :: .body h o b :: k))
  | body :
      Step p steps depth (.live n stack s (.body h o b :: k))
        (.live n stack s (.top h o b :: k))
  | call {id : Nat} (paid : RuntimeEntry.step n steps = some m) (target : p id = some f)
      (inputs : bindArgs s args = some params) (fits : params.length ≤ f.locals.length)
      (room : RuntimeEntry.enter (stack.length + 1) depth = some (stack.length + 2)) :
      Step p steps depth (.live n stack s (.block (.call d id args :: rest) :: k))
        (.live m (⟨suspended s args, .block rest :: k, d, args⟩ :: stack)
          (setup f.locals.length params) [.block f.body])
  | ret (paid : RuntimeEntry.step n steps = some m)
      (value : o.typed (read s) = some v) :
      Step p steps depth (.live n stack s (.block (.ret o :: rest) :: k))
        (.done m stack s v)
  | resume (copy : restore finals 0 s args = some post)
      (write : put post d v = some next) :
      Step p steps depth (.done n (⟨s, k, d, args⟩ :: stack) finals v) (.live n stack next k)

/-- Any finite terminating history of the projected driver. -/
inductive Run (p : Program) (steps depth : Nat) (v : Value) (used : Nat) : State → Prop where
  | finish : Run p steps depth v used (.done used [] finals v)
  | next (go : Step p steps depth x y) (tail : Run p steps depth v used y) :
      Run p steps depth v used x

end NativeProof.Frames
