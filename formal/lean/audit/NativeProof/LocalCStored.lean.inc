import LocalCImages

/-!
Insert header_word after the original assignment. The C expression
computing an assigned value is an input. The readiness proof considers
every effect the original store or update can produce. The eight read
bytes come from that effect, even if the field was uninitialized before
a store. Only the reserve site also reads a flag. Subobject selection,
alignment and valid pointer representations are supplied by the caller.
-/
namespace NativeProof.LocalCStored
open LocalCFrame (Action Effect Memory Visible Byte Cell target inside permit window
  evaluate install accesses)
open LocalCEvaluation (Tree Eval Inserts Ready chain Policy Files)
open LocalCMove (Public Readable)
open LocalCImages (Certified CanOpen Field wordAt reserve scalar textOut fields)
open LocalCTransferLog (Clock)

inductive Writes (addr : Nat) : Action → Prop where
  | store {xs : List Byte} (size : xs.length = 8) : Writes addr (.store addr xs)
  | update (step : List Byte → List Byte) (post : Bool) : Writes addr (.update addr 8 step post)

structure Address (addr : Nat) : Prop where
  nonnull : addr ≠ 0
  aligned : addr % 8 = 0
  bound : addr + 8 < 2^64

variable {a : Action} {e : Effect} {addr : Nat} {v : Visible} {m : Memory} {c : Clock}

theorem destination (w : Writes addr a) : target a = ⟨addr,8⟩ := by
  cases w with
  | store size => simp [target, size]
  | update => rfl

theorem permission (w : Writes addr a) (visible : Public v addr 8) : permit v .program a = true := by
  have pub : LocalCFrame.covered v ⟨addr,8⟩ true = true := by
    apply (LocalCFrame.covered_iff ..).mpr
    intro i hi
    change addr ≤ i ∧ i < addr + 8 at hi
    simpa only [Nat.add_sub_of_le hi.1] using visible (i-addr) (by omega)
  rw [permit, destination w]
  cases w with
  | store => simp [LocalCFrame.source, pub]; rfl
  | update => simp [LocalCFrame.source, pub]

private theorem width (w : Writes addr a) (ok : evaluate m a = some e) : e.writes.length = 8 := by
  simp only [evaluate] at ok
  split at ok
  · split at ok
    · rename_i n
      cases ok
      rw [n, destination w]
    · contradiction
  · contradiction

theorem field (w : Writes addr a) (loc : Address addr) (ok : evaluate m a = some e) :
    Field (install m a e) addr := by
  refine ⟨loc.nonnull, loc.aligned, loc.bound, ?_⟩
  intro i hi
  obtain ⟨_, rfl, _, dst⟩ := accesses ok
  have place : inside (target a) (addr+i) := by simp [destination w, inside, hi]
  have mem := List.mem_of_getElem? (dst _ place).2
  cases w <;> simp only [LocalCFrame.plan, List.mem_map] at mem <;>
    obtain ⟨b, _, eq⟩ := mem <;> exact ⟨b, eq.symm⟩

-- The logged value follows the bytes written, even when a postfix
-- expression itself returns old bytes.
theorem value (w : Writes addr a) (ok : evaluate m a = some e) :
    scalar (install m a e) addr 8 = LocalCTest.little (e.writes.map LocalCFrame.value) := by
  have size := width w ok
  have same : window (install m a e) ⟨addr,8⟩ = e.writes := by
    apply List.ext_getElem
    · simp [window, size]
    · intro i _ he
      have bound : i < 8 := size ▸ he
      simp [window, install, destination w, inside, bound, List.getElem?_eq_getElem he]
  rw [scalar, same]

inductive Site where
  | capacity
  | pointer (reverse : Bool) (flag : Nat)
  | increment
  | decrement

def number : Site → Nat
  | .capacity => 0
  | .pointer .. => 1
  | .increment => 2
  | .decrement => 3

def observation (c : Clock) (addr : Nat) : Site → Tree Unit
  | .pointer reverse flag => reserve reverse c addr flag
  | s => wordAt c (number s) addr

def state (m : Memory) : Site → Nat
  | .pointer _ flag => scalar m flag 1
  | _ => 0

-- A flag outside the assignment must be initialized independently.
-- The byte proof does not depend on disjointness.
def Argument (m : Memory) (addr : Nat) : Site → Prop
  | .pointer _ flag => flag ≠ 0 ∧ flag + 1 < 2^64 ∧
      (¬ inside ⟨addr,8⟩ flag → ∃ b, m flag = .byte b)
  | _ => True

variable {site : Site}

theorem flagRead {flag : Nat} (w : Writes addr a)
    (bytes : Field (install m a e) addr)
    (live : ¬ inside ⟨addr,8⟩ flag → ∃ b, m flag = .byte b) :
    Readable (install m a e) flag 1 := by
  intro i hi
  have h : i = 0 := by omega
  rw [h, Nat.add_zero]
  by_cases within : inside ⟨addr,8⟩ flag
  · change addr ≤ flag ∧ flag < addr+8 at within
    simpa only [Nat.add_sub_of_le within.1] using bytes.live (flag-addr) (by omega)
  · simpa only [install, destination w, if_neg within] using live within

def emitted (p : Policy) (f : Files) (c : Clock) (site : Site) (addr : Nat)
    (e : Effect) (out : Memory) : Files :=
  textOut p f (fields 87 c (number site) addr
    (LocalCTest.little (e.writes.map LocalCFrame.value)) (state out site))

theorem afterWrite (v : Visible) (p : Policy) (f : Files) (clock : CanOpen c)
    (active : c.inside = true) (loc : Address addr)
    (w : Writes addr a) (arg : Argument m addr site) (ok : evaluate m a = some e) :
    Certified v p (install m a e) f (observation c addr site)
      (emitted p f c site addr e (install m a e)) := by
  have bytes := field w loc ok
  rw [emitted, ← value w ok]
  cases site with
  | capacity | increment | decrement =>
    simp only [observation, number, state]
    apply LocalCImages.wordAtSafe v p f clock active (by decide) bytes
  | pointer reverse flag =>
    obtain ⟨nonnull, bound, old⟩ := arg
    exact LocalCImages.reserveSafe v p f clock reverse active bytes nonnull bound
      (flagRead w bytes old)

def original (a : Action) : Tree Effect := .access a .done

def observed (a : Action) (c : Clock) (addr : Nat) (site : Site) : Tree Effect :=
  .access a fun e => chain (fun _ => .done e) (observation c addr site)

private theorem erased : Inserts v (.done ()) (observation c addr site) := by
  cases site with
  | capacity | increment | decrement =>
    simp only [observation, wordAt]
    exact LocalCImages.observeInserts fun _ => LocalCImages.wordInserts
  | pointer reverse flag =>
    rw [observation, reserve]
    split <;> exact LocalCImages.observeInserts fun _ =>
      LocalCImages.observeInserts fun _ => LocalCImages.wordInserts

theorem inserted (w : Writes addr a) (visible : Public v addr 8) :
    Inserts v (original a) (observed a c addr site) := by
  apply Inserts.access (permission w visible)
  intro e
  exact LocalCEvaluation.sequence (k := fun _ => .done e) (l := fun _ => .done e)
    erased (fun _ => .done)

theorem ready (p : Policy) (f : Files) (clock : CanOpen c) (active : c.inside = true)
    (loc : Address addr) (w : Writes addr a) (arg : Argument m addr site) :
    Ready p (observed a c addr site) m f := by
  rw [observed, Ready]
  intro e ok
  have certified := afterWrite (fun _ => true) p f clock active loc w arg ok
  exact LocalCMove.continueReady certified.inserted certified.ready (fun _ _ _ => True.intro)

theorem carry {p : Policy} {f g : Files} {t : Memory} {q : Tree Unit} {u : Unit} {es}
    (run : Eval p q m f u t g es) (x : Effect) :
    Eval p (chain (fun _ => .done x) q) m f x t g es := by
  induction run with
  | done => exact .done
  | access got _ ih => rw [chain]; exact .access got ih
  | probe got _ ih => rw [chain]; exact .probe got ih
  | send got _ ih => rw [chain]; exact .send got ih
  | forward got _ ih => rw [chain]; exact .forward got ih
  | log got _ ih => rw [chain]; exact .log got ih

-- Given just one successful original action, construct both executions.
theorem execute (p : Policy) (f : Files) (clock : CanOpen c) (active : c.inside = true)
    (loc : Address addr) (w : Writes addr a) (arg : Argument m addr site)
    (ok : evaluate m a = some e) :
    let out := install m a e
    Eval p (original a) m f e out f [.access a e] ∧
    Eval p (observed a c addr site) m f e out (emitted p f c site addr e out) [.access a e] :=
  ⟨.access ok .done, .access ok (carry (afterWrite (fun _ => true) p f clock active loc w arg ok).run e)⟩

theorem short :
    (¬ Writes addr (.store addr [0])) ∧
    (¬ Writes addr (.update addr 4 id false)) ∧
    (¬ Writes addr (.release addr 8)) := by
  constructor
  · intro h
    cases h with
    | store size => contradiction
  · constructor <;> intro h <;> cases h

theorem missingOutside (p : Policy) (f : Files) (reverse : Bool) {flag : Nat}
    (w : Writes addr a) (away : ¬ inside ⟨addr,8⟩ flag)
    (missing : LocalCFrame.initialized (m flag) = false) :
    ¬ Ready p (observation c addr (.pointer reverse flag)) (install m a e) f := by
  rw [observation]
  apply LocalCImages.missingFlag
  simpa only [install, destination w, if_neg away] using missing

-- At byte-map level an overlapping flag reads the updated low byte,
-- even for a postfix operator. This exercises the order of observation.
theorem changed :
    let m : Memory := fun _ => .byte 0
    let a := Action.update 8 8 (fun _ => [1,0,0,0,0,0,0,0]) true
    let e := LocalCFrame.plan a (window m ⟨8,8⟩)
    evaluate m a = some e ∧ e.result = .bytes (List.replicate 8 0) ∧
    scalar (install m a e) 8 8 = 1 ∧ state (install m a e) (.pointer true 8) = 1 :=
  ⟨rfl, rfl, rfl, rfl⟩

run_cmd do
  checkNativeProofAxioms ``destination
  checkNativeProofAxioms ``flagRead
  checkNativeProofAxioms ``carry
  checkNativeProofAxioms ``permission
  checkNativeProofAxioms ``field
  checkNativeProofAxioms ``value
  checkNativeProofAxioms ``afterWrite
  checkNativeProofAxioms ``inserted
  checkNativeProofAxioms ``ready
  checkNativeProofAxioms ``execute
  checkNativeProofAxioms ``short
  checkNativeProofAxioms ``missingOutside
  checkNativeProofAxioms ``changed

end NativeProof.LocalCStored
