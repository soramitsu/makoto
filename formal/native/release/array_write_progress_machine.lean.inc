
namespace Norito.Release.ArrayWriteProgress
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

private def signed (w bits : Nat) : Int := if w < 2^(bits-1) then w else (w : Int)-2^bits

def followsEdge (pc w : Nat) (dest : Option Nat) : Bool :=
  if w = 0xd65f03c0 then dest.isNone else match dest with
    | none => false
    | some q =>
      if w >>> 26 = 5 then (q : Int) == (pc : Int) + signed (w%2^26) 26
      else if w &&& 0xff000010 = 0x54000000 || w &&& 0x7e000000 = 0x34000000 then
        q == pc+1 || (q : Int) == (pc : Int) + signed ((w >>> 5)%2^19) 19
      else q == pc+1

def follows (ws : Array Nat) (dest : Option Nat) : List Nat → Bool
  | [] => true
  | p::ps => (ws[p]?.map (fun w => followsEdge p w (ps.head? <|> dest))).getD false && follows ws dest ps

def permitted (b : Branch) : List Arm := [.badStart,.badCount,.empty,.begin_ .fixed,.begin_ .compact,.begin_ .dense,
    .item .fixed true,.item .fixed false,.item .compact true,.item .compact false] ++
    (if b = .direct then [.item .dense true,.item .dense false] else [.enterSpin,.spin])

def Arm.dest : Arm → Option Nat
  | .begin_ l => some (bodyPC l)
  | .item l last => if last then none else some (bodyPC l)
  | .enterSpin | .spin => some 59
  | _ => none

def State.pc (a : Args) : State → Nat | .entry => 0 | .spinning => 59 | .body _ => bodyPC a.layout

def Result.pc (a : Args) : Result → Option Nat | .next t => t.pc a | _ => none

def valid (ws : Array Nat) (mode : Branch) := (permitted mode).all fun arm => follows ws arm.dest arm.trace

theorem connects {a : Args} {b s arm out} (row : advance b a s = (arm,out)) (live : out ≠ .outside) :
    arm ∈ permitted b ∧ arm.trace.head? = some (s.pc a) ∧ arm.dest = out.pc a := by
  cases s <;> cases b <;> cases l : a.layout
  all_goals simp only [advance,l] at row
  all_goals repeat' split at row
  all_goals cases row
  all_goals first | exact False.elim (live rfl) | simp [permitted,Arm.trace,Arm.dest,Result.pc,State.pc,l,span,bodyPC]
  all_goals first | decide +kernel | simp_all

inductive NativeRuns (ws : Array Nat) (b : Branch) (a : Args) : State → Nat → Option Nat → Prop where
  | ret {s arm v} (row : advance b a s = (arm,.ret v)) (start : arm.trace.head? = some (s.pc a))
      (path : follows ws none arm.trace = true) : NativeRuns ws b a s arm.cost v
  | more {s arm t n v} (row : advance b a s = (arm,.next t)) (start : arm.trace.head? = some (s.pc a))
      (path : follows ws (some (t.pc a)) arm.trace = true) (tail : NativeRuns ws b a t n v) :
      NativeRuns ws b a s (arm.cost+n) v

theorem nativeOfRuns {ws mode a s n v} (checked : valid ws mode = true)
    (run : Runs mode a s n v) : NativeRuns ws mode a s n v := by
  induction run with
  | ret row =>
    obtain ⟨member,starts,dest⟩ := connects row (by simp)
    have path := List.all_eq_true.mp checked _ member
    rw [dest] at path
    exact .ret row starts path
  | more row _ ih =>
    obtain ⟨member,starts,dest⟩ := connects row (by simp)
    have path := List.all_eq_true.mp checked _ member
    rw [dest] at path
    exact .more row starts path ih

theorem runsOfNative {ws mode a s n v} (run : NativeRuns ws mode a s n v) : Runs mode a s n v := by
  induction run with
  | ret row _ _ => exact .ret row
  | more row _ _ _ ih => exact .more row ih

end Norito.Release.ArrayWriteProgress
