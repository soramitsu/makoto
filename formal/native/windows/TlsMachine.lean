import TlsRetry
import Arm64
import X86

/-!
Symbolically execute the two retry intervals using the Windows release
decoders. Only the bytes and relocations come from TlsRetry. No step reads
a block's operation tag. Every decoded jump follows its image-relative PC.
Call and return together are an external transition: assume a valid stack,
normal return, preservation of the Windows ABI nonvolatiles and the stated
result widths. The entry register assignment and provider replies are inputs.
No facts about the internals of the provider or scheduler are inferred.
-/
namespace Windows.Tls.Retry.Machine

def bytes (a : Arch) : List Nat :=
  let (n, text, _) := encode a
  (List.range n).map fun i => (text / 256^(n-1-i)) % 256

def decode (a : Arch) (pc : Nat) : Option Insn :=
  let code := (bytes a).drop pc
  match a with
  | .x64 => X86.decode pc code
  | .arm => Arm64.decode pc ((code.take 4).foldr (fun b acc => b + 256 * acc) 0)

deriving instance DecidableEq for Windows.Expr

abbrev Regs := Nat → Expr

-- Expression slots 0..6 are role, channel, owner, deadline and response words.
def entry (a : Arch) : Regs := fun i =>
  match a, i with
  | .x64, 15 | .arm, 20 => .reg 0
  | .x64, 7 | .arm, 19 => .reg 1
  | .x64, 14 | .arm, 21 => .reg 2
  | .x64, 6 | .arm, 24 => .reg 3
  | .x64, 5 => .lit (.num 0)
  | _, _ => .lit .unknown

def live (a : Arch) (g : Regs) : List Expr :=
  (match a with | .x64 => [15, 7, 14, 6, 5] | .arm => [20, 19, 21, 24]).map g

def subst (g : Regs) : Expr → Expr
  | .reg i => g i
  | .lit v => .lit v
  | .low n x => .low n (subst g x)
  | .merge n x y => .merge n (subst g x) (subst g y)
  | .bin op x y => .bin op (subst g x) (subst g y)
  | .choose c x y => .choose (subst g c) (subst g x) (subst g y)
  | .load n x => .load n (subst g x)

-- The decoded effects are simultaneous. Every RHS reads the old bank.
def update (g : Regs) : List Effect → Option Regs
  | [] => some g
  | .set i x :: xs => do
    let rest ← update g xs
    return fun j => if j == i then subst g x else rest j
  | _ => none

inductive Call where
  | clear
  | handshake (server : Bool) (ch : Expr)
  | classify (ch rc : Expr)
  | wait (owner writing deadline : Expr)
  deriving DecidableEq

inductive Tree where
  | invalid
  | retry (saved : List Expr)
  | done (status : Expr)
  | call (event : Call) (next : Tree)
  | branch (cond : Expr) (yes no : Tree)
  deriving DecidableEq

def invoke (a : Arch) (g : Regs) (name : String) : Option (Regs × Call) := do
  let arg := fun i => g (match a, i with
    | .x64, 0 => 1 | .x64, 1 => 2 | .x64, _ => 8 | .arm, n => n)
  let ret := fun (v : Expr) i =>
    if i == 0 then v else
    if (match a with
        | .x64 => [3, 4, 5, 6, 7, 12, 13, 14, 15].contains i
        | .arm => decide (19 ≤ i ∧ i ≤ 29)) then g i else .lit .unknown
  if name == "ERR_clear_error" then return (ret (.lit .unknown), .clear)
  if name == "SSL_accept" || name == "SSL_connect" then
    return (ret (.reg 4), .handshake (name == "SSL_accept") (arg 0))
  if name == "SSL_get_error" then return (ret (.reg 5), .classify (arg 0) (arg 1))
  guard (name == "mk_tls_wait")
  return (ret (.reg 6), .wait (arg 0) (arg 1) (arg 2))

-- Require the normal return-address effect and unrelocated zero displacement.
def callSite (a : Arch) (pc : Nat) (i : Insn) : Option String := do
  let offset ← match a, i.effects with
    | .x64, [.store 8 (.bin .sub (.reg 4) (.lit (.num 8))) (.lit (.image n)),
             .set 4 (.bin .sub (.reg 4) (.lit (.num 8))), .jump (.lit (.image t))] => do
      guard (n == i.next && t == n && n == pc + 5)
      pure (pc+1)
    | .arm, [.set 30 (.lit (.image n)), .jump (.lit (.image t))] => do
      guard (n == i.next && t == pc && n == pc + 4)
      pure pc
    | _, _ => none
  (encode a).2.2.lookup offset

-- Stop on the back edge or at the cleanup join (RBX or X24).
def execute (a : Arch) : Nat → Nat → Regs → Tree
  | 0, _, _ => .invalid
  | n+1, pc, g =>
    if pc == (encode a).1 then .done (g (match a with | .x64 => 3 | .arm => 24))
    else match decode a pc with
    | none => .invalid
    | some i =>
      let go := fun t => if t == 0 then Tree.retry (live a g) else execute a n t g
      match i.effects with
      | [.jump (.lit (.image t))] => go t
      | [.jump (.choose c (.lit (.image t)) (.lit (.image f)))] =>
        .branch (subst g c) (go t) (go f)
      | _ =>
        match callSite a pc i with
        | some name => match invoke a g name with
          | some (after, e) => .call e (execute a n i.next after)
          | none => .invalid
        | none => match update g i.effects with
          | some after => execute a n i.next after
          | none => .invalid

def num (n : Nat) := Expr.lit (.num n)
def eqz (e : Expr) := Expr.bin .eq e (num 0)
def zf (a : Arch) (x : Expr) (n : Nat) :=
  match a with
  | .x64 => eqz (.low 32 (.bin .sub (.low 32 x) (num n)))
  | .arm => Expr.bin .eq (.low 32 x) (num n)

-- A closed expression tree used to factor kernel reduction from the
-- arithmetic proofs. The equality below checks the entire tree, including
-- both successors of every conditional jump and live inputs on retry.
def normal (a : Arch) : Tree :=
  let full := fun (x : Expr) => match a with | .x64 => x | .arm => Expr.low 64 x
  let diff := match a with
    | .x64 => Expr.low 32 (.low 64 (.bin .add (.reg 5) (num (word - 2))))
    | .arm => Expr.low 32 (.bin .sub (.low 32 (.reg 5)) (num 2))
  let z := zf a diff 1
  let c := Expr.bin .lt (.low 32 diff) (num 1)
  let hi := match a with
    | .x64 => eqz (.bin .bor z c)
    | .arm => Expr.bin .band (eqz c) (eqz z)
  let writing := match a with
    | .x64 => Expr.merge 8 (.low 32 (num 0)) (zf a (.reg 5) 3)
    | .arm => Expr.low 32 (.choose (eqz (zf a (.reg 5) 3)) (num 0) (.bin .add (num 0) (num 1)))
  let wait := Tree.call (.wait (full (.reg 2)) writing (full (.reg 3)))
    (.branch (eqz (.reg 6)) (.retry (live a (entry a))) (.done (full (.reg 6))))
  let rc := Expr.low 32 (.reg 4)
  let err := Tree.call (.classify (full (.reg 1)) (match a with | .x64 => rc | .arm => .low 32 rc))
    (.branch hi (.done (full (num (word - 71)))) wait)
  let hs := fun server => Tree.call (.handshake server (full (.reg 1)))
    (.branch (zf a (.reg 4) 1) (.done (full (num 0))) err)
  .call .clear (.branch (eqz (zf a (.reg 0) 3)) (hs false) (hs true))

theorem checked (a : Arch) : execute a 28 0 (entry a) = normal a := by
  cases a <;> decide +kernel

-- The evaluator only observes pure expressions in these seven values.
-- This independent check forbids use of memory or a clobbered register,
-- including in a branch that would be infeasible for a particular input.
def pureExpr : Expr → Bool
  | .lit (.num _) => true
  | .reg n => n < 7
  | .low _ x => pureExpr x
  | .merge _ x y | .bin _ x y => pureExpr x && pureExpr y
  | .choose c x y => pureExpr c && pureExpr x && pureExpr y
  | _ => false

def pureCall : Call → Bool
  | .clear => true
  | .handshake _ x => pureExpr x
  | .classify x y => pureExpr x && pureExpr y
  | .wait x y z => pureExpr x && pureExpr y && pureExpr z

def valid : Tree → Bool
  | .invalid => false
  | .retry regs => regs.all pureExpr
  | .done v => pureExpr v
  | .call e t => pureCall e && valid t
  | .branch c t f => pureExpr c && valid t && valid f

theorem supported (a : Arch) : valid (execute a 28 0 (entry a)) = true := by
  rw [checked]
  cases a <;> decide +kernel

abbrev Result := Trace × List Nat

def env (s : Live) (r : Response) : Nat → Nat := fun i =>
  match i with
  | 0 => match s.role with | .unauthenticated => 0 | .verified => 1 | .client => 2 | .server => 3
  | 1 => s.channel.toNat
  | 2 => s.owner.toNat
  | 3 => s.deadline.toNat
  | 4 => r.rc.toNat
  | 5 => r.error.toNat
  | 6 => r.waited.toNat
  | _ => 0

-- As in Windows.eval, restricted to the pure numeric expressions above.
-- The supported check excludes the fallback cases before observation.
def eval (g : Nat → Nat) : Expr → Nat
  | .lit (.num n) => n
  | .reg i => g i
  | .low bits x => (eval g x) % 2^bits
  | .merge bits x y => (eval g x) / 2^bits * 2^bits + (eval g y) % 2^bits
  | .bin op x y => arith op (eval g x) (eval g y)
  | .choose c x y => if eval g c = 0 then eval g y else eval g x
  | _ => 0

def event (g : Nat → Nat) : Call → Event
  | .clear => .clear
  | .handshake server x => .handshake server (BitVec.ofNat 64 (eval g x))
  | .classify x y => .classify (BitVec.ofNat 64 (eval g x)) (BitVec.ofNat 32 (eval g y))
  | .wait x y z => .wait (BitVec.ofNat 64 (eval g x))
      (decide (BitVec.ofNat 32 (eval g y) ≠ 0)) (BitVec.ofNat 64 (eval g z))

def observe (g : Nat → Nat) : Tree → List Event → Result
  | .invalid, _ => (([], .invalid), [])
  | .retry regs, es => ((es, .retry), regs.map (eval g))
  | .done x, es => ((es, .done (BitVec.ofNat 64 (eval g x))), [])
  | .call c t, es => observe g t (es ++ [event g c])
  | .branch c t f, es => if eval g c = 0 then observe g f es else observe g t es

def saved (a : Arch) (s : Live) (r : Response) :=
  (live a (entry a)).map (eval (env s r))

-- Arithmetic forms of x64 ZF/CF and ARM64 Z/C conditions. In particular
-- the x64 LEA uses a signed displacement before truncation to 32 bits.
def cmp (a : Arch) (x y : Nat) :=
  match a with
  | .x64 => arith .eq (arith .sub (x % 2^32) y % 2^32) 0
  | .arm => arith .eq (x % 2^32) y

def higher (a : Arch) (e : Nat) :=
  let v := match a with
    | .x64 => arith .add e (word - 2) % word % 2^32
    | .arm => arith .sub (e % 2^32) 2 % 2^32
  let z := cmp a v 1
  let c := arith .lt (v % 2^32) 1
  match a with
  | .x64 => arith .eq (arith .bor z c) 0
  | .arm => arith .band (arith .eq c 0) (arith .eq z 0)

def writeFlag (a : Arch) (e : Nat) :=
  let z := cmp a e 3
  match a with
  | .x64 => z % 256
  | .arm => (if arith .eq z 0 = 0 then 1 else 0) % 2^32

def symbolic (a : Arch) (s : Live) (r : Response) : Result :=
  let w := fun x => match a with | .arm => x % word | .x64 => x
  let ch := BitVec.ofNat 64 (w s.channel.toNat)
  let es := [Event.clear, .handshake (decide (s.role = .server)) ch]
  if cmp a r.rc.toNat 1 = 0 then
    let y := match a with
      | .arm => r.rc.toNat % 2^32 % 2^32
      | .x64 => r.rc.toNat % 2^32
    let es := es ++ [.classify ch (BitVec.ofNat 32 y)]
    if higher a r.error.toNat = 0 then
      let writing := decide (BitVec.ofNat 32 (writeFlag a r.error.toNat) ≠ 0)
      let es := es ++ [.wait (BitVec.ofNat 64 (w s.owner.toNat)) writing
                       (BitVec.ofNat 64 (w s.deadline.toNat))]
      if arith .eq r.waited.toNat 0 = 0 then ((es, .done (BitVec.ofNat 64 (w r.waited.toNat))), [])
      else ((es, .retry), saved a s r)
    else ((es, .done (-71)), [])
  else ((es, .done 0), [])

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
theorem reduce (a : Arch) (s : Live) (r : Response) :
    observe (env s r) (normal a) [] = symbolic a s r := by
  obtain ⟨role, channel, owner, deadline⟩ := s
  have dispatch (m : Arch) : arith .eq (cmp m (match role with
      | .unauthenticated => 0 | .verified => 1 | .client => 2 | .server => 3) 3) 0 = 0 ↔ role = .server := by
    cases m <;> cases role <;> decide +kernel
  have hx := dispatch .x64
  have ha := dispatch .arm
  simp only [cmp] at hx ha
  cases a <;>
    simp only [normal, observe, event, eqz, zf, num, eval, env, List.map, entry, live, saved,
      symbolic, cmp, higher, writeFlag]
  · simp only [hx]
    by_cases h : role = .server <;> simp only [h, if_true, if_false,
      show 0 % 2^32 / 2^8 * 2^8 = 0 from rfl, Nat.zero_add] <;> rfl
  · simp only [ha]
    by_cases h : role = .server <;> simp only [h, if_true, if_false] <;> rfl

theorem compareFlag (a : Arch) (x y : Nat) (h : y < 2^32) :
    cmp a x y = if x % 2^32 = y then 1 else 0 := by
  cases a
  · simp only [cmp, arith, word]
    (repeat' split) <;> omega
  · rfl

theorem compareHigh (a : Arch) (e : BitVec 32) :
    higher a e.toNat = if e ≠ 2 ∧ e ≠ 3 then 1 else 0 := by
  have l := e.isLt
  by_cases small : e.toNat < 2
  · have low : e = 0 ∨ e = 1 := by
      have : e.toNat = 0 ∨ e.toNat = 1 := by omega
      exact this.imp (fun h => BitVec.eq_of_toNat_eq h) (fun h => BitVec.eq_of_toNat_eq h)
    rcases low with rfl | rfl <;> cases a <;> decide +kernel
  have offset : (e.toNat + (2^64 - 2)) % 2^32 = e.toNat - 2 := by
    rw [show e.toNat + (2^64 - 2) = (e.toNat - 2) + 2^32 * 2^32 by omega,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have offset' : (e.toNat + 2^64 - 2 % 2^64) % 2^32 = e.toNat - 2 := by
    rw [show e.toNat + 2^64 - 2 % 2^64 = e.toNat + (2^64 - 2) by omega, offset]
  have eq (v : BitVec 32) : e = v ↔ e.toNat = v.toNat :=
    ⟨fun h => by rw [h], BitVec.eq_of_toNat_eq⟩
  dsimp only [higher]
  rw [compareFlag _ _ _ (by decide)]
  simp only [ne_eq, eq, show (2 : BitVec 32).toNat = 2 from rfl, show (3 : BitVec 32).toNat = 3 from rfl]
  cases a <;>
    simp only [arith, word, Nat.mod_eq_of_lt (show e.toNat - 2 < 2^32 by omega),
      Nat.mod_mod_of_dvd _ (show 2^32 ∣ 2^64 from by decide), Nat.mod_eq_of_lt l, offset, offset'] <;>
    (repeat' split) <;>
    first | rfl | (simp only [Nat.reduceOr, Nat.reduceAnd] at *; first | omega | exact absurd True.intro (by assumption))

theorem flag (a : Arch) (e : BitVec 32) :
    decide (BitVec.ofNat 32 (writeFlag a e.toNat) ≠ 0) = decide (e = 3) := by
  unfold writeFlag
  rw [compareFlag _ _ _ (by decide), Nat.mod_eq_of_lt e.isLt]
  have eq : e.toNat = 3 ↔ e = 3 := ⟨fun h => BitVec.eq_of_toNat_eq h, fun h => by rw [h]; rfl⟩
  simp only [eq]
  cases a <;> by_cases h : e = 3 <;> simp only [h, if_true, if_false] <;> rfl

def frame (a : Arch) (s : Live) (r : Response) (t : Trace) : Result :=
  (t, match t.2 with | .retry => saved a s r | _ => [])

theorem transfer (a : Arch) (s : Live) (r : Response) :
    symbolic a s r = frame a s r (expected s r) := by
  have ok : r.rc.toNat = 1 ↔ r.rc = 1 :=
    ⟨fun h => BitVec.eq_of_toNat_eq h, fun h => by rw [h]; rfl⟩
  have ready : r.waited.toNat = 0 ↔ r.waited = 0 :=
    ⟨fun h => BitVec.eq_of_toNat_eq h, fun h => by rw [h]; rfl⟩
  simp only [symbolic, compareFlag a _ 1 (by decide), compareHigh, flag,
    Nat.mod_eq_of_lt r.rc.isLt, ok, arith, ready, expected]
  cases a <;> simp only [word, Nat.mod_eq_of_lt s.channel.isLt, Nat.mod_eq_of_lt s.owner.isLt,
    Nat.mod_eq_of_lt s.deadline.isLt, Nat.mod_eq_of_lt r.waited.isLt,
    BitVec.ofNat_toNat]
  all_goals (repeat' split) <;> first | rfl | contradiction | omega

def pass (a : Arch) (s : Live) (r : Response) :=
  let tree := execute a 28 0 (entry a)
  if valid tree then observe (env s r) tree [] else (([], .invalid), [])

theorem one (a : Arch) (s : Live) (r : Response) :
    pass a s r = frame a s r (walk a s r 6 0 []) := by
  simp only [pass, supported, if_true]
  rw [checked, reduce, transfer, step]

theorem trace (a : Arch) (s : Live) (r : Response) :
    (pass a s r).1 = walk a s r 6 0 [] := by rw [one]; rfl

theorem correspondence (a : Arch) (s : Live) (rs : List Response) :
    let observed := history (fun r => (pass a s r).1) s.role rs
    observed = history (expected s) s.role rs ∧
      observed.status = some (run s.role (rs.map reply)) := by
  simp only [trace]
  exact Retry.correspondence a s rs

end Windows.Tls.Retry.Machine
