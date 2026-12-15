import DeferredCPU

/-!
Live state at words 76 and 130. A fast cut keeps both increments, the
opening limbs needed by publication, and the running negative counter.
A slow cut retains the two spilled low words and status register x1.
The readback is deliberately independent of the incoming CPU.
-/
namespace NiuePay.A64.Deferred
open NiuePay.Batch
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

structure Opening where
  p : Word
  ch : Word
  cl : Word
  wh : Word
  wl : Word

def reserve (s : Totals) : Opening := ⟨s.p,s.ch,s.cl,s.wh,s.wl⟩

inductive Stop where
  | done (out : Outcome Totals)
  | fast (i : Word) (d : Totals) (start : Opening) (neg : Word)
  | slow (i : Word) (d : Totals)

def Stop.cut : Stop → Cut
  | .done out => .done out
  | .fast i d _ _ => .loop true i d
  | .slow i d => .loop false i d

def pack (s : Totals) : Cut → Stop
  | .done out => .done out
  | .loop true i d => .fast i d (reserve s) (-(s.p + d.m) - i)
  | .loop false i d => .slow i d

theorem recover (s : Totals) (c : Cut) : (pack s c).cut = c := by
  cases c with
  | done => rfl
  | loop b => cases b <;> rfl

def abi (s : Totals) : CPU where
  x := fun j =>
    if j == 0 then .totals
    else if j ≤ 7 then .desc (j - 1)
    else if 19 ≤ j ∧ j ≤ 30 then .saved j else .unknown
  stack := fun _ => .unknown
  dst := field s
  frame := false

def saves : List (Nat × Nat) :=
  [(48,28),(56,27),(64,26),(72,25),(80,24),(88,23),
   (96,22),(104,21),(112,20),(120,19),(128,29),(136,30)]

private def savedAt (off : Nat) : Value :=
  match saves.lookup off with
  | some r => .saved r
  | none => .unknown

private def saved : Value → Nat → Bool
  | .saved j, r => j == r
  | _, _ => false

private def data : Value → Nat → Bool
  | .data j, c => j == c
  | _, _ => false

/-- Untouched fields are unknown at a row cut. A normal return after any
row must supply every one of the twelve words from the actual stores. -/
def atHead (fast : Bool) (o : Opening) (d : Totals) (i neg : Word) : CPU where
  x := fun j => match j with
    | 0 => .totals
    | 1 => if fast then .unknown else .small 3
    | 3 => .word (if fast then o.p else d.p)
    | 4 => .word d.m
    | 5 => .data 4
    | 8 => .index i
    | 9 => .word d.qh
    | 10 => .word d.ql
    | 12 => .word (if fast then o.wh else d.wh)
    | 13 => .word d.pl
    | 14 => .word d.ph
    | 15 => if fast then .word neg else .unknown
    | 17 => .word d.sh
    | 19 => .len 0
    | 20 => .data 0
    | 21 => .data 1
    | 22 => .data 2
    | 23 => .data 3
    | 24 => .data 7
    | 25 => if fast then .word d.p else .unknown
    | 26 => .word (if fast then d.wh else d.sl)
    | 27 => .word (if fast then d.wl else d.ch)
    | 28 => if fast then .word d.ch else .unknown
    | 30 => if fast then .word d.cl else .unknown
    | _ => .unknown
  stack := fun off => match off with
    | 0 => if fast then .word d.sl else .unknown
    | 8 => if fast then .word o.ch else .unknown
    | 16 => .data 6
    | 24 => .data 5
    | 32 => .word (if fast then o.cl else d.cl)
    | 40 => .word (if fast then o.wl else d.wl)
    | _ => savedAt off
  dst := fun _ => .unknown
  frame := true

def head (n : Lengths) (s : CPU) (fast : Bool) : Option Stop := do
  guard (s.frame && !s.dirty)
  let .totals := s.x 0 | none
  let .len 0 := s.x 19 | none
  guard (saves.all fun (k,r) => saved (s.stack k) r)
  guard ([(20,0),(21,1),(22,2),(23,3),(5,4),(24,7)].all fun (r,j) => data (s.x r) j)
  guard (data (s.stack 16) 6 && data (s.stack 24) 5)
  let x := fun r => scalar n (s.x r)
  let slot := fun k => scalar n (s.stack k)
  if fast then
    return .fast (← x 8)
      ⟨← x 4, ← x 17, ← slot 0, ← x 28, ← x 30, ← x 26, ← x 27,
       ← x 25, ← x 9, ← x 10, ← x 14, ← x 13⟩
      ⟨← x 3, ← slot 8, ← slot 32, ← x 12, ← slot 40⟩ (← x 15)
  else
    guard ((← small (s.x 1)) == 3)
    return .slow (← x 8)
      ⟨← x 4, ← x 17, ← x 26, ← x 27, ← slot 32, ← x 12, ← slot 40,
       ← x 3, ← x 9, ← x 10, ← x 14, ← x 13⟩

theorem fastRoundTrip (n : Lengths) (o : Opening) (d : Totals) (i neg : Word) :
    head n (atHead true o d i neg) true = some (.fast i d o neg) := rfl

theorem slowRoundTrip (n : Lengths) (o : Opening) (d : Totals) (i neg : Word) :
    head n (atHead false o d i neg) false = some (.slow i d) := rfl

def finish (n : Lengths) (s : CPU) : Option Stop := do
  guard (!s.frame && saves.all fun (_,r) => saved (s.x r) r)
  let f := fun k => scalar n (s.dst k)
  let out : Totals :=
    ⟨← f 0, ← f 8, ← f 16, ← f 24, ← f 32, ← f 40, ← f 48,
     ← f 56, ← f 64, ← f 72, ← f 80, ← f 88⟩
  return .done ⟨out, ← scalar n (s.x 0), ← small (s.x 1)⟩

abbrev Program := Nat → Option Op

private def branch (s : CPU) (cond : Cond) (yes no : Option Stop) : Option Stop := do
  match cond with
  | .eq => (← s.z).pick yes no
  | .ne => (← s.z).pick no yes
  | .lo => (← s.c).pick no yes
  | .hs => (← s.c).pick yes no
  | .hi => (← s.hi).pick yes no

def run (program : Program) (n : Lengths) (row : Option Row) :
    Nat → Nat → CPU → Option Stop
  | 0, _, _ => none
  | fuel+1, pc, s =>
    let go := fun k st =>
      if k == 76 then head n st true else if k == 130 then head n st false
      else run program n row fuel k st
    match program pc with
    | none => none
    | some .ret => finish n s
    | some (.jump dest) => go dest s
    | some (.bCond cond dest) => branch s cond (go dest s) (go (pc+1) s)
    | some (.cbz narrow nonzero a dest) => do
      let yes := if nonzero then pc+1 else dest
      let no := if nonzero then dest else pc+1
      if narrow then
        let w ← small (s.x a)
        if w = 0 then go yes s else go no s
      else
        let w ← scalar n (s.x a)
        if w = 0 then go yes s else go no s
    | some (.tbnz a 0 dest) =>
      match s.x a with
      | .bit p => p.pick (go dest s) (go (pc+1) s)
      | _ => none
    | some op => (transfer n row s op).bind (go (pc+1))

def enter (p : Program) (n : Lengths) (s : Totals) : Option Stop :=
  run p n none 128 0 (abi s)

def fastPath (p : Program) (n : Lengths) (s d : Totals) (i : Word) (r : Row) :=
  run p n (some r) 128 76 (atHead true (reserve s) d i (-(s.p + d.m) - i))

def slowPath (p : Program) (n : Lengths) (d : Totals) (i : Word) (r : Row) :=
  run p n (some r) 128 130 (atHead false (reserve d) d i 0)

#print axioms recover
#print axioms fastRoundTrip
#print axioms slowRoundTrip
end NiuePay.A64.Deferred

