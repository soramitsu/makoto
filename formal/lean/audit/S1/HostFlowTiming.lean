import HostFlowLocal

/-! Count the executed statements along each path. Finishing a nested
    block costs no tick and resumes the parent. A return discards any
    remaining work in this activation. -/
namespace Makoto.S1.HostLive.StaticFlow.Sequence
open Schema Raw Full Goal
set_option autoImplicit false
set_option maxHeartbeats 4000000

mutual
def chain (p : Schema.Program) : Block → Bool
  | [] => true
  | [⟨.Return _,_,_⟩] => true
  | ⟨.If c yes no,_,_⟩::rest => stays c && chain p yes && chain p no && chain p rest
  | ⟨.Switch _ cases,_,_⟩::rest => chainCases p cases && chain p rest
  | ⟨.Call (some d) (.Fn j) xs [],_,_⟩::rest =>
    Machine.marked p (.Call (some d) (.Fn j) xs []) && chain p rest
  | ⟨k,_,_⟩::rest => localOp k && chain p rest

def chainCases (p : Schema.Program) : List SwitchArm → Bool
  | [] => true
  | ⟨_,code⟩::cs => chain p code && chainCases p cs
end

def combine (join : Nat → Nat → Nat) : List Nat → Nat
  | [] => 0
  | [v] => v
  | a::b::cs => join a (combine join (b::cs))

mutual
def paths (join : Nat → Nat → Nat) : Block → Nat → Nat
  | [],after => after
  | ⟨.Return _,_,_⟩::_,_ => 1
  | ⟨.If _ yes no,_,_⟩::rest,after =>
    let tail := paths join rest after
    join (paths join yes tail) (paths join no tail) + 1
  | ⟨.Switch _ cases,_,_⟩::rest,after =>
    let tail := paths join rest after
    combine join (casePaths join cases tail) + 1
  | _::rest,after => paths join rest after + 1

def casePaths (join : Nat → Nat → Nat) : List SwitchArm → Nat → List Nat
  | [],_ => []
  | ⟨_,code⟩::cs,after => paths join code after :: casePaths join cs after
end

def ticks (join : Nat → Nat → Nat) (code : Block) := paths join code 0

def pendingTicks (join : Nat → Nat → Nat) : Raw.Spine Window → Nat
  | .block x :: tail => paths join (machine.rest x) (pendingTicks join tail)
  | _ => 0

def Timing (low high n : Nat) (code : Block) (spine : Raw.Spine Window) :=
  low ≤ n + paths min code (pendingTicks min spine) ∧
  n + paths max code (pendingTicks max spine) ≤ high

variable {low high n : Nat} {site : Nat} {sp : Schema.Span} {xs : Block}
  {spine : Raw.Spine Window}

theorem ordinaryTime {k : StmtKind} (kind : localOp k = true)
    (bound : Timing low high n (⟨k,site,sp⟩::xs) spine) :
    Timing low high (n+1) xs spine := by
  have one (join : Nat → Nat → Nat) (a : Nat) :
      paths join (⟨k,site,sp⟩::xs) a = paths join xs a + 1 := by
    cases k <;> first | contradiction | simp [paths]
  unfold Timing at *
  rw [one,one] at bound
  omega

theorem choose {c : Schema.Operand} {yes no : Block} {next : Window} (v : Bool)
    (rest : machine.rest next = xs)
    (bound : Timing low high n (⟨.If c yes no,site,sp⟩::xs) spine) :
    Timing low high (n+1) (if v then yes else no) (.block next :: spine) := by
  simp only [Timing,paths] at bound
  cases v <;> simp only [Timing,pendingTicks,rest,if_true,Bool.false_eq_true,if_false] <;> omega

end Makoto.S1.HostLive.StaticFlow.Sequence
