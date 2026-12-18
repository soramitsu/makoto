import CoreBytes
import FlowFamily
import FlowGen

/- The normal form of the claim sequence for the two-procedure family.
The reduction proof below relates these positions to the symbolic executor
without assuming that any of the claims holds. -/
namespace Makoto.S1.Bridge
namespace Sites

def start (c : Config) : List Term :=
  [Emit.word (.var 0), .gt (.var 0) (.int c.minInput)]

def minus (c : Config) : Term := .sub (.var 0) (.int c.step)

def seed (c : Config) : List Term :=
  [Emit.word (.var 0), .le (.var 0) (.int c.maxSeed),
   .eq (.var 1) (.var 0), Emit.word (.var 1)]

def headFacts (c : Config) : List Term :=
  seed c ++ [Emit.word (.var 2), .le (.var 2) (.int c.bound),
    .eq (.var 3) (.decide (.gt (.var 2) (.int c.stop)))]

def loopBody (c : Config) : List Term :=
  headFacts c ++ [.eq (.var 3) (.bool true),
    .eq (.var 4) (.decide (.gt (.var 2) (.int c.threshold)))]

def yes : Term := .eq (.var 4) (.bool true)
def no : Term := .eq (.var 4) (.bool false)
def input (c : Config) : Term :=
  match c.argument with
  | some k => .int k
  | none => .var 2

def merged (c : Config) : List Term :=
  loopBody c ++ [.or yes no,
    .imp yes (Emit.word (.var 5)),
    .imp yes (.eq (.var 5) (.sub (input c) (.int c.contractStep))),
    .imp yes (.eq (.var 6) (.var 5)),
    .imp yes (.eq (.var 7) (.var 6)),
    .imp yes (Emit.word (.var 7)),
    .imp no (.eq (.var 8) (.int c.reset)),
    .imp no (Emit.word (.var 8)),
    .imp yes (.eq (.var 9) (.var 7)),
    .imp no (.eq (.var 9) (.var 8))]

def kept (c : Config) : Term := .le (.var 9) (.int c.bound)

def params : List (String × Carrier) := [("x0_seed",.int),("x0_n",.int)]
def atHead := params ++ [("x1_n",.int),("t0_0",.bool)]
def inside := atHead ++ [("t1_0",.bool)]
def joined := inside ++ [("cr5",.int),("t2_0",.int),("x2_n",.int),("x3_n",.int),("x4_n",.int)]

end Sites
open Sites

def emitted (c : Config) : List Goal :=
  [⟨"main::prev#s0.overflow.1","overflow",[("x0_x",.int)],start c,Emit.word (minus c)⟩,
   ⟨"main::prev#s1.postcondition.1","postcondition",[("x0_x",.int),("t0_0",.int)],
      start c ++ [.eq (.var 1) (minus c), Emit.word (.var 1)],
      .eq (.var 1) (.sub (.var 0) (.int c.contractStep))⟩,
   ⟨"main::drain#s1.invariant_entry.1","invariant_entry",params,seed c,
      .le (.var 1) (.int c.bound)⟩,
   ⟨"main::drain#s1.invariant_preserved.1","invariant_preserved",joined,merged c,kept c⟩,
   ⟨"main::drain#s1.termination.1","termination",joined,merged c ++ [kept c],
      .and (.le (.int 0) (.var 2)) (.lt (.var 9) (.var 2))⟩,
   ⟨"main::drain#s5.precondition.1","precondition",inside,loopBody c ++ [yes],
      .gt (input c) (.int c.minInput)⟩,
   ⟨"main::drain#s8.postcondition.1","postcondition",atHead,
      headFacts c ++ [.eq (.var 3) (.bool false)],.eq (.var 2) (.int c.expected)⟩]

set_option maxRecDepth 50000
set_option maxHeartbeats 10000000

-- Reduce once for each argument shape, leaving all constants symbolic.
private theorem reg_shape :
    (fun c : Config => generate (table { c with argument := none })) =
    (fun c => some (emitted { c with argument := none })) := by core_refl

private theorem num_shape :
    (fun c : Config => fun k : Nat => generate (table { c with argument := some k })) =
    (fun c k => some (emitted { c with argument := some k })) := by core_refl

theorem shape (c : Config) : generate (table c) = some (emitted c) := by
  cases h : c.argument with
  | none => simpa [← h] using congrFun reg_shape c
  | some k => simpa [← h] using congrFun (congrFun num_shape c) k

end Makoto.S1.Bridge
