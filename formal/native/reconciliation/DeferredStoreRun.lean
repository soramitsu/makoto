import DeferredStores

/-!
Execute the x0 writes in each returning segment of the linked code.
The replay follows the same branches as the tagged machine. Every
successful step either preserves the record bank or has a bounded
x0 byte update. The final record is read using the original address,
since on return x0 itself holds the number of accepted rows.

Only the record lives in this byte memory. Private stack effects,
register values and input reads still come from the tagged CPU.
-/
namespace NiuePay.A64.Deferred.StoreRun
open NiuePay.Batch Stores
open Bytes (Memory Call Writes)
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

variable {n : Lengths} {row : Option Row} {x : Call} {pc : Nat} {cpu next : CPU}
    {mem : Memory} {op : Op}

private def bases : Op → Bool
  | .str _ r _ | .stp _ _ r _ => r == 0 || r == 31
  | _ => true

private theorem base (site : code pc = some op) : bases op = true := by
  rw [codeEq] at site
  have all : llvm.all bases = true := by rfl
  exact List.all_eq_true.mp all op (List.mem_of_getElem? site)

private def source (s : CPU) (r : Nat) := if r == 31 then Value.small 0 else s.x r

-- Two specializations of CPU.store at the only decoded bases. The
-- change steps below check definitional equality with transfer.
private def writeSlot (s : CPU) (off : Nat) (v : Value) : Option CPU := do
  guard (off % 8 == 0)
  guard (s.frame && off < 144)
  return {s with stack := fun j => if j == off then v else s.stack j}

private def writeDst (s : CPU) (off : Nat) (v : Value) : Option CPU := do
  guard (off % 8 == 0)
  let .totals := s.x 0 | none
  guard (off < 96)
  return {s with dst := fun j => if j == off then v else s.dst j, dirty := true}

private theorem tagged {a size : Nat} (hit : span op = some (a,size))
    (ok : transfer n row cpu op = some next) : cpu.x 0 = .totals := by
  cases op <;> try contradiction
  · rename_i u v b k
    cases b <;> try contradiction
    change (writeDst cpu k (source cpu u)).bind
      (fun mid => writeDst mid (k+8) (source cpu v)) = _ at ok
    obtain ⟨t, first, _⟩ := Option.bind_eq_some_iff.mp ok
    cases h : cpu.x 0 <;> simp [writeDst, h] at first <;> rfl
  · rename_i u b k
    cases b <;> try contradiction
    change writeDst cpu k (source cpu u) = _ at ok
    cases h : cpu.x 0 <;> simp [writeDst, h] at ok <;> rfl

private theorem unchanged (site : code pc = some op) (miss : span op = none)
    (ok : transfer n row cpu op = some next) : next.dst = cpu.dst := by
  have bp := base site
  cases op
  case str a b d =>
    simp [bases] at bp
    rcases bp with rfl|rfl
    · contradiction
    · change writeSlot cpu d (source cpu a) = _ at ok
      simp only [writeSlot, Option.bind_eq_bind, Option.bind_eq_some_iff, pure,
        Option.some.injEq] at ok
      rcases ok with ⟨_,_,_,_,rfl⟩
      rfl
  case stp a b c d =>
    simp [bases] at bp
    rcases bp with rfl|rfl
    · contradiction
    · change (writeSlot cpu d (source cpu a)).bind
        (fun mid => writeSlot mid (d+8) (source cpu b)) = _ at ok
      simp only [writeSlot, Option.bind_eq_bind, Option.bind_eq_some_iff, pure,
        Option.some.injEq] at ok
      rcases ok with ⟨_,⟨_,_,_,_,rfl⟩,_,_,_,_,rfl⟩
      rfl
  case' tst r mask => rcases mask with _|_|mask
  case' cset _ c => cases c
  case' cinc _ _ c => cases c
  case' csinc _ _ _ c => cases c
  case' csel _ _ _ c => cases c
  all_goals try contradiction
  all_goals
    simp only [transfer] at ok
    repeat' (split at ok <;> try contradiction)
    all_goals try contradiction
    all_goals
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at ok
      repeat' (rcases ok with ⟨_,_,ok⟩)
      rfl

/-- Propagate the control decision without inspecting the result type. -/
private def condition {α : Type} (s : CPU) (c : Cond) (yes no : Option α) : Option α := do
  match c with
  | .eq => (← s.z).pick yes no
  | .ne => (← s.z).pick no yes
  | .lo => (← s.c).pick no yes
  | .hs => (← s.c).pick yes no
  | .hi => (← s.hi).pick yes no

private def dispatch {α : Type} (n : Lengths) (s : CPU) (pc : Nat)
    (exit : Option α) (go : Nat → Option α) (linear : Op → Option α) :
    Option Op → Option α
  | none => none
  | some .ret => exit
  | some (.jump k) => go k
  | some (.bCond c k) => condition s c (go k) (go (pc+1))
  | some (.cbz narrow nonzero a dest) => do
    let yes := if nonzero then pc+1 else dest
    let no := if nonzero then dest else pc+1
    if narrow then
      let w ← small (s.x a)
      if w = 0 then go yes else go no
    else
      let w ← scalar n (s.x a)
      if w = 0 then go yes else go no
  | some (.tbnz a 0 dest) =>
    match s.x a with
    | .bit p => p.pick (go dest) (go (pc+1))
    | _ => none
  | some op => linear op

private def resume (n : Lengths) (row : Option Row) (fuel k : Nat)
    (st : CPU) : Option Stop :=
  if k == 76 then head n st true else if k == 130 then head n st false
  else run code n row fuel k st

private theorem runEquation (n : Lengths) (row : Option Row) (fuel pc : Nat) (s : CPU) :
    run code n row (fuel+1) pc s =
      dispatch n s pc (finish n s) (fun k => resume n row fuel k s)
        (fun op => (transfer n row s op).bind (resume n row fuel (pc+1))) (code pc) := by
  rw [run]
  cases code pc with
  | none => rfl
  | some op =>
    cases op <;> rfl

/-- Replay the same segment, collecting only x0 writes. Reaching a
fresh loop cut never counts as returning a physical record. -/
def replay (n : Lengths) (row : Option Row) (x : Call) (unknown : Nat → Nat → Word) :
    Nat → Nat → CPU → Memory → Option Memory
  | 0, _, _, _ => none
  | fuel+1, pc, s, m =>
    let go := fun k t now => if k == 76 then none else if k == 130 then none
      else replay n row x unknown fuel k t now
    dispatch n s pc (some m) (fun k => go k s m)
      (fun op => (transfer n row s op).bind fun next =>
        go (pc+1) next (emit m x n s (unknown pc) op)) (code pc)

private def Related (x : Call) (m : Memory) (out : Outcome Totals)
    (st : Option Stop) (now : Option Memory) :=
  st = some (.done out) → ∃ post, now = some post ∧
    Bytes.readOpening post x = some out.totals ∧ Outside m post x 0 96

variable {out : Outcome Totals} {a b : Option Stop} {c d : Option Memory}

private theorem picked (t : Test) (yes : Related x mem out a c)
    (no : Related x mem out b d) : Related x mem out (t.pick a b) (t.pick c d) := by
  unfold Test.pick
  split
  · exact yes
  · exact no

private theorem pickedOpt (t : Option Test) (yes : Related x mem out a c)
    (no : Related x mem out b d) :
    Related x mem out (t.bind fun p => p.pick a b) (t.bind fun p => p.pick c d) := by
  cases t with
  | none => intro h; contradiction
  | some p => exact picked p yes no

private theorem conditionEq (s : CPU) (cond : Cond) (yes : Related x mem out a c)
    (no : Related x mem out b d) :
    Related x mem out (condition s cond a b) (condition s cond c d) := by
  cases cond
  · exact pickedOpt s.z yes no
  · exact pickedOpt s.z no yes
  · exact pickedOpt s.c yes no
  · exact pickedOpt s.c no yes
  · exact pickedOpt s.hi yes no

private theorem dispatchEq {go : Nat → Option Stop} {go' : Nat → Option Memory}
    {lin : Op → Option Stop} {lin' : Op → Option Memory}
    (n : Lengths) (s : CPU) (pc : Nat) (op : Option Op)
    (exit : Related x mem out a c) (jump : ∀ k, Related x mem out (go k) (go' k))
    (straight : ∀ v, op = some v → Related x mem out (lin v) (lin' v)) :
    Related x mem out (dispatch n s pc a go lin op) (dispatch n s pc c go' lin' op) := by
  cases op with
  | none => intro h; contradiction
  | some v =>
    cases v <;> try exact straight _ rfl
    case ret => exact exit
    case jump => exact jump _
    case bCond => exact conditionEq _ _ (jump _) (jump _)
    case cbz narrow nonzero r dest =>
      cases narrow
      · simp only [dispatch, Bool.false_eq_true, if_false]
        cases scalar n (s.x r) with
        | none => intro h; contradiction
        | some w =>
          simp only [Option.bind_eq_bind, Option.bind_some]
          split <;> exact jump _
      · simp only [dispatch, if_true]
        cases small (s.x r) with
        | none => intro h; contradiction
        | some w =>
          simp only [Option.bind_eq_bind, Option.bind_some]
          split <;> exact jump _
    case tbnz r i dest =>
      cases i with
      | succ => exact straight _ rfl
      | zero =>
        simp only [dispatch]
        cases s.x r <;> first | exact picked _ (jump _) (jump _) | (intro h; contradiction)

private theorem untouched (miss : span op = none) (unknown : Nat → Word) :
    emit mem x n cpu unknown op = mem := by
  cases op <;> try rfl
  · rename_i a b base off
    cases base <;> first | contradiction | rfl
  · rename_i a base off
    cases base <;> first | contradiction | rfl

theorem instruction (region : Region x) (rep : Represents mem x n cpu)
    (site : code pc = some op) (ok : transfer n row cpu op = some next)
    (unknown : Nat → Word) :
    let now := emit mem x n cpu unknown op
    Represents now x n next ∧ Outside mem now x 0 96 := by
  cases hit : span op with
  | none =>
    rw [untouched hit]
    refine ⟨?_, fun _ _ => rfl⟩
    unfold Represents
    rw [unchanged site hit ok]
    exact rep
  | some pair =>
    obtain ⟨k, size⟩ := pair
    have bound := (bounded site hit).2
    obtain ⟨repr, outside⟩ := storeStep region (tagged hit ok) rep site hit ok unknown
    exact ⟨repr, fun p hp => outside p (by omega)⟩

private theorem headNe (n : Lengths) (cpu : CPU) (fast : Bool) :
    head n cpu fast ≠ some (.done out) := by
  intro bad
  unfold head at bad
  obtain ⟨_, _, bad⟩ := Option.bind_eq_some_iff.mp bad
  split at bad <;> try contradiction
  split at bad <;> try contradiction
  cases fast <;>
    simp [Option.bind_eq_some_iff] at bad

private theorem replayEq (region : Region x) (rep : Represents mem x n cpu)
    (unknown : Nat → Nat → Word) (fuel pc : Nat) :
    Related x mem out (run code n row fuel pc cpu) (replay n row x unknown fuel pc cpu mem) := by
  induction fuel generalizing pc cpu mem with
  | zero => intro done; contradiction
  | succ fuel ih =>
    have visit : ∀ (m : Memory) (st : CPU) (k : Nat), Represents m x n st →
        Related x m out (resume n row fuel k st)
          (if k == 76 then none else if k == 130 then none
            else replay n row x unknown fuel k st m) := by
      intro m st k h
      unfold resume
      split
      · intro done; exact False.elim (headNe _ _ _ done)
      split
      · intro done; exact False.elim (headNe _ _ _ done)
      exact ih h k
    rw [runEquation, replay]
    refine dispatchEq _ _ _ _ ?_ ?_ ?_
    · intro done
      exact ⟨mem, rfl, result region rep done, fun _ _ => rfl⟩
    · intro k
      exact visit _ _ _ rep
    · intro op site
      cases step : transfer n row cpu op with
      | none => intro done; contradiction
      | some next =>
        obtain ⟨nextRep, outside⟩ := instruction region rep site step (unknown pc)
        intro done
        obtain ⟨post, eq, correct, stable⟩ := visit _ _ (pc+1) nextRep done
        exact ⟨post, eq, correct, fun p hp => (stable p hp).trans (outside p hp)⟩

/-- The resulting bytes are fixed even if a non-scalar tagged source
is assigned an arbitrary word at each site and register. -/
theorem returned {fuel : Nat} (region : Region x) (rep : Represents mem x n cpu)
    (done : run code n row fuel pc cpu = some (.done out)) (unknown : Nat → Nat → Word) :
    ∃ post, replay n row x unknown fuel pc cpu mem = some post ∧
      Bytes.readOpening post x = some out.totals ∧ Outside mem post x 0 96 :=
  replayEq region rep unknown fuel pc done

#print axioms instruction
#print axioms returned
end NiuePay.A64.Deferred.StoreRun
