import AdapterCall
import DeferredOutput

/-!
The Rust closure keeps its tuple pointer and captured reference in
x19 and x20. The first two calls also carry the expected count in
x21. Check the adapter's register destinations and recover each saved
register tag from the actual CPU at the returning batch instruction.
-/
namespace NiuePay.A64.Deferred.Preserve
open NiuePay.Batch
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

/-- Destinations of the observed adapter subset. The load and store
forms use offsets without base writeback. BL writes LR. -/
def destinations (w : Nat) : Option (List Nat) :=
  let d := w % 32
  let b := w / 65536 % 32
  let a := w / 32 % 32
  let op := w / 0x400000
  if w ≥ 2^32 then none
  else if w / 0x4000000 == 0x25 then some [30]
  else if w == 0xd65f03c0 || w / 0x1000000 == 0x54 ||
          w / 0x1000000 == 0xb5 then some []
  else if op == 0xa9000000 / 0x400000 || op == 0xf9000000 / 0x400000 then some []
  else if op == 0xa9400000 / 0x400000 then some [d, w / 1024 % 32]
  else if op == 0xf9400000 / 0x400000 || op == 0x91000000 / 0x400000 ||
          op == 0xd1000000 / 0x400000 || w == 0xd350fd2a || w == 0xd37df04c ||
          w / 0x200000 == 0x294 || w / 0x200000 == 0x694 ||
          w == 0xaa0003e0 + 65536*b + d || w == 0x8b000000 + 65536*b + 32*a + d ||
          w == 0xeb000000 + 65536*b + 32*a + d then some [d]
  else none

def safeWord (w : Nat) : Bool :=
  match destinations w with
  | some ds => ds.all (fun r => r < 19 || r > 28)
  | none => false

theorem adapter : AdapterCall.image.all safeWord = true := by rfl

/-- The proof applies to any instruction in the adapter, in either
direction of a branch. Values in other registers are unrestricted. -/
theorem untouched {w : Nat} {ds : List Nat} {r : Nat} (mem : w ∈ AdapterCall.image)
    (ok : destinations w = some ds) (lo : 19 ≤ r) (hi : r ≤ 28) : r ∉ ds := by
  have good := List.all_eq_true.mp adapter w mem
  rw [safeWord, ok] at good
  intro bad
  have outside := List.all_eq_true.mp good r bad
  simp only [Bool.or_eq_true, decide_eq_true_eq] at outside
  omega

example : safeWord 0xa94953fd = false := by rfl
example : safeWord 0xaa0003f5 = false := by rfl

variable {n : Lengths} {s : CPU} {row : Option Row} {out : Outcome Totals}

private def tag : Value → Nat → Bool
  | .saved j, r => j == r
  | _, _ => false

theorem restored (done : finish n s = some (.done out)) :
    s.frame = false ∧ ∀ r, 19 ≤ r → r ≤ 30 → s.x r = .saved r := by
  unfold finish at done
  obtain ⟨witness, checked, _⟩ := Option.bind_eq_some_iff.mp done
  change guard (!s.frame && saves.all fun (_,r) => tag (s.x r) r) = some witness at checked
  have good : (!s.frame && saves.all fun (_,r) => tag (s.x r) r) = true := by
    apply Classical.byContradiction
    intro no
    simp [guard, no] at checked
  obtain ⟨released, kept⟩ := Bool.and_eq_true _ _ |>.mp good
  refine ⟨by simpa using released, ?_⟩
  intro r lo hi
  have allRegs : ∀ j : Fin 12, saves.any (fun p => p.2 == 19 + j.val) = true := by decide
  have listed := allRegs ⟨r - 19, by omega⟩
  simp only [Nat.add_sub_of_le lo, List.any_eq_true, beq_iff_eq] at listed
  obtain ⟨⟨offset,q⟩, member, eq⟩ := listed
  change q = r at eq
  subst q
  have ok : tag (s.x r) r = true :=
    List.all_eq_true.mp kept (offset,r) member
  cases val : s.x r <;> simp [tag, val] at ok
  rw [ok]

-- Stop at RET with the actual register file. A cut is not a RET.
private def branchCPU (s : CPU) (cond : Cond) (yes no : Option (Nat × CPU)) : Option (Nat × CPU) := do
  match cond with
  | .eq => (← s.z).pick yes no
  | .ne => (← s.z).pick no yes
  | .lo => (← s.c).pick no yes
  | .hs => (← s.c).pick yes no
  | .hi => (← s.hi).pick yes no

def terminal (n : Lengths) (row : Option Row) :
    Nat → Nat → CPU → Option (Nat × CPU)
  | 0, _, _ => none
  | fuel+1, pc, s =>
    let go := fun k st =>
      if k == 76 then none else if k == 130 then none
      else terminal n row fuel k st
    match code pc with
    | none => none
    | some .ret => some (pc, s)
    | some (.jump dest) => go dest s
    | some (.bCond cond dest) => branchCPU s cond (go dest s) (go (pc+1) s)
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

private def Related (n : Lengths) (out : Outcome Totals)
    (result : Option Stop) (last : Option (Nat × CPU)) :=
  result = some (.done out) →
    ∃ k cpu, last = some (k,cpu) ∧ code k = some .ret ∧ finish n cpu = some (.done out)

variable {a b : Option Stop} {c d : Option (Nat × CPU)}

private theorem picked (p : Test) (yes : Related n out a c) (no : Related n out b d) :
    Related n out (p.pick a b) (p.pick c d) := by
  unfold Test.pick
  split
  · exact yes
  · exact no

private theorem pickedOpt (t : Option Test) (yes : Related n out a c)
    (no : Related n out b d) :
    Related n out (t.bind fun p => p.pick a b) (t.bind fun p => p.pick c d) := by
  cases t with
  | none => intro h; contradiction
  | some p => exact picked p yes no

private theorem headNe (n : Lengths) (cpu : CPU) (fast : Bool) :
    head n cpu fast ≠ some (.done out) := by
  intro bad
  unfold head at bad
  obtain ⟨_, _, bad⟩ := Option.bind_eq_some_iff.mp bad
  split at bad <;> try contradiction
  split at bad <;> try contradiction
  cases fast <;> simp [Option.bind_eq_some_iff] at bad

private theorem traced (fuel pc : Nat) (cpu : CPU) :
    Related n out (run code n row fuel pc cpu) (terminal n row fuel pc cpu) := by
  induction fuel generalizing pc cpu with
  | zero => intro h; contradiction
  | succ fuel ih =>
    let go := fun k st =>
      if k == 76 then head n st true else if k == 130 then head n st false
      else run code n row fuel k st
    let follow := fun k st =>
      if k == 76 then none else if k == 130 then none
      else terminal n row fuel k st
    have visit (k : Nat) (st : CPU) : Related n out (go k st) (follow k st) := by
      unfold go follow
      split
      · intro done; exact False.elim (headNe _ _ _ done)
      split
      · intro done; exact False.elim (headNe _ _ _ done)
      exact ih k st
    have linear (op : Op) :
        Related n out ((transfer n row cpu op).bind (go (pc+1)))
          ((transfer n row cpu op).bind (follow (pc+1))) := by
      cases transfer n row cpu op with
      | none => intro done; contradiction
      | some next => exact visit _ next
    rw [run, terminal]
    cases site : code pc with
    | none => intro done; contradiction
    | some v =>
      cases v <;> try exact linear _
      case ret => exact fun h => ⟨pc,cpu,rfl,site,h⟩
      case jump => exact visit _ cpu
      case bCond cond dest =>
        cases cond with
        | eq => exact pickedOpt cpu.z (visit dest cpu) (visit (pc+1) cpu)
        | ne => exact pickedOpt cpu.z (visit (pc+1) cpu) (visit dest cpu)
        | lo => exact pickedOpt cpu.c (visit (pc+1) cpu) (visit dest cpu)
        | hs => exact pickedOpt cpu.c (visit dest cpu) (visit (pc+1) cpu)
        | hi => exact pickedOpt cpu.hi (visit dest cpu) (visit (pc+1) cpu)
      case cbz narrow nonzero r dest =>
        cases narrow
        · simp only [Bool.false_eq_true, if_false]
          cases scalar n (cpu.x r) with
          | none => intro h; contradiction
          | some w =>
            simp only [Option.bind_eq_bind, Option.bind_some]
            split <;> exact visit _ cpu
        · simp only [if_true]
          cases small (cpu.x r) with
          | none => intro h; contradiction
          | some w =>
            simp only [Option.bind_eq_bind, Option.bind_some]
            split <;> exact visit _ cpu
      case tbnz r i dest =>
        cases i with
        | succ => exact linear _
        | zero =>
          dsimp only
          cases cpu.x r <;> first | exact picked _ (visit dest cpu) (visit (pc+1) cpu) | (intro h; contradiction)

theorem returned {fuel pc : Nat} (done : run code n row fuel pc s = some (.done out)) :
    ∃ k cpu, terminal n row fuel pc s = some (k,cpu) ∧ code k = some .ret ∧
      finish n cpu = some (.done out) ∧ cpu.frame = false ∧
      ∀ r, 19 ≤ r → r ≤ 30 → cpu.x r = .saved r := by
  obtain ⟨k,cpu,trace,site,success⟩ := traced fuel pc s done
  exact ⟨k,cpu,trace,site,success,restored success⟩

theorem reached {m : Bytes.Memory} {x : Bytes.Call} {t : Totals} {read : Nat → Option Row}
    (opening : Bytes.Opening m x t)
    (actual : walk Linked.fast Linked.slow n t read n.kind.toNat (Linked.entry n t) = some out) :
    ∃ p k cpu, Output.lastPath n t read n.kind.toNat (Output.start t) = some p ∧
      Output.evaluate n p = some (.done out) ∧
      terminal n p.row 128 p.pc p.cpu = some (k,cpu) ∧ code k = some .ret ∧
      finish n cpu = some (.done out) ∧ cpu.frame = false ∧
      ∀ r, 19 ≤ r → r ≤ 30 → cpu.x r = .saved r := by
  obtain ⟨p,last,_,done⟩ := Output.reached (p := Output.start t) (s := t) (read := read)
    (fuel := n.kind.toNat) (Stores.initial opening n) actual
  obtain ⟨k,cpu,ret⟩ := returned done
  exact ⟨p,k,cpu,last,done,ret⟩

#print axioms adapter
#print axioms untouched
#print axioms restored
#print axioms returned
#print axioms reached
end NiuePay.A64.Deferred.Preserve
