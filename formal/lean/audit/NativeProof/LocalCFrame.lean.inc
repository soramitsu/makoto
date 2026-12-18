/-!
One byte map for the program and its observers. Addresses may coincide.
Program reads and writes must stay in the visible set. A probe may read
either side but may write, allocate or release only outside that set.

Actions give the addresses and operands of a particular evaluation. The
model checks byte validity and takes move sources from the old state. It
does not infer pointer provenance, object boundaries, alignment, argument
evaluation order, or the actions produced by a C expression.
-/
namespace NativeProof.LocalCFrame

abbrev Byte := Fin 256

inductive Cell where
  | freed
  | uninit
  | byte (b : Byte)
  deriving DecidableEq

abbrev Memory := Nat → Cell
abbrev Visible := Nat → Bool

structure Region where
  base : Nat
  size : Nat
  deriving DecidableEq

abbrev inside (r : Region) (i : Nat) := r.base ≤ i ∧ i < r.base + r.size

def apart (r s : Region) := decide
  (r.size = 0 ∨ s.size = 0 ∨ r.base + r.size ≤ s.base ∨ s.base + s.size ≤ r.base)

theorem apart_iff (r s : Region) :
    apart r s = true ↔ ∀ i, inside r i → ¬ inside s i := by
  simp only [apart, decide_eq_true_eq, inside]
  constructor
  · intro h i a b
    omega
  · intro h
    have a := h r.base
    have b := h s.base
    omega

def covered (v : Visible) (r : Region) (want : Bool) :=
  (List.range r.size).all fun i => v (r.base+i) == want

theorem covered_iff (v : Visible) (r : Region) (want : Bool) :
    covered v r want = true ↔ ∀ i, inside r i → v i = want := by
  simp only [covered, List.all_eq_true, List.mem_range, beq_iff_eq, inside]
  constructor
  · intro h i hi
    simpa only [Nat.add_sub_of_le hi.1] using h (i-r.base) (by omega)
  · intro h i hi
    exact h _ (by omega)

inductive Role where
  | program
  | probe
  deriving DecidableEq

-- The update function is pure and receives only the bytes actually loaded.
-- Its result must have exactly the same width. A postfix update returns
-- the old bytes even though its memory effect installs the new ones.
inductive Action where
  | load (p n : Nat)
  | store (p : Nat) (xs : List Byte)
  | allocate (p n : Nat)
  | release (p n : Nat)
  | update (p n : Nat) (f : List Byte → List Byte) (post : Bool)
  | move (dst src n : Nat) (allowOverlap : Bool)

def source : Action → Region
  | .load p n | .update p n .. | .move _ p n _ => ⟨p,n⟩
  | _ => ⟨0,0⟩

def target : Action → Region
  | .load .. => ⟨0,0⟩
  | .store p xs => ⟨p,xs.length⟩
  | .allocate p n | .release p n | .update p n .. | .move p _ n _ => ⟨p,n⟩

def permit (v : Visible) (role : Role) (a : Action) : Bool :=
  match role with
  | .program => covered v (source a) true && covered v (target a) true
  | .probe => covered v (target a) false

theorem probe_apart (r : Region) (a : Action) :
    permit (fun i => decide (inside r i)) .probe a = true ↔ apart (target a) r = true := by
  simp only [permit, covered_iff, decide_eq_false_iff_not, apart_iff]

def window (m : Memory) (r : Region) :=
  (List.range r.size).map fun i => m (r.base+i)

def initialized : Cell → Bool
  | .byte _ => true
  | _ => false

-- Only initialized sources pass evaluate. For a move the stored cells
-- come directly from the snapshot rather than a changing destination.
def value : Cell → Byte
  | .byte b => b
  | _ => 0

inductive Result where
  | bytes (xs : List Byte)
  | address (p : Nat)
  | unit
  deriving DecidableEq

structure Effect where
  reads : List Byte
  writes : List Cell
  result : Result
  deriving DecidableEq

def plan (a : Action) (old : List Cell) : Effect :=
  let xs := old.map value
  match a with
  | .load .. => ⟨xs, [], .bytes xs⟩
  | .store _ ys => ⟨[], ys.map Cell.byte, .bytes ys⟩
  | .allocate p n => ⟨[], List.replicate n .uninit, .address p⟩
  | .release _ n => ⟨[], List.replicate n .freed, .unit⟩
  | .update _ _ f post =>
    let ys := f xs
    ⟨xs, ys.map Cell.byte, .bytes (if post then xs else ys)⟩
  | .move dst .. => ⟨xs, old, .address dst⟩

def writable : Action → Cell → Bool
  | .allocate .., c => c == .freed
  | _, c => c != .freed

def legal (a : Action) : Bool :=
  match a with
  | .move _ _ _ false => apart (target a) (source a)
  | _ => true

def evaluate (m : Memory) (a : Action) : Option Effect :=
  let old := window m (source a)
  if legal a && old.all initialized && (window m (target a)).all (writable a) then
    let e := plan a old
    if e.writes.length = (target a).size then some e else none
  else none

def install (m : Memory) (a : Action) (e : Effect) : Memory := fun i =>
  if inside (target a) i then e.writes[i-(target a).base]?.getD .uninit else m i

private theorem member (m : Memory) {r : Region} {i : Nat} (h : inside r i) :
    m i ∈ window m r := by
  unfold inside at h
  exact List.mem_map.mpr ⟨i-r.base, List.mem_range.mpr (by omega), by rw [Nat.add_sub_of_le h.1]⟩

-- Each input byte is initialized before the action. The model permits
-- storing into a live uninitialized cell. It never silently pads an output.
theorem accesses {m : Memory} {a : Action} {e : Effect} (ok : evaluate m a = some e) :
    legal a = true ∧ e = plan a (window m (source a)) ∧
    (∀ i, inside (source a) i → ∃ b, m i = .byte b) ∧
    (∀ i, inside (target a) i → writable a (m i) = true ∧
      e.writes[i-(target a).base]? = some (install m a e i)) := by
  simp only [evaluate] at ok
  split at ok
  · rename_i checks
    split at ok
    · rename_i width
      cases ok
      obtain ⟨first, dst⟩ := Bool.and_eq_true_iff.mp checks
      obtain ⟨legal, src⟩ := Bool.and_eq_true_iff.mp first
      refine ⟨legal, rfl, ?_, ?_⟩
      · intro i hi
        have valid := List.all_eq_true.mp src _ (member m hi)
        cases h : m i <;> simp [h, initialized] at valid ⊢
      · intro i hi
        refine ⟨List.all_eq_true.mp dst _ (member m hi), ?_⟩
        have bound : i-(target a).base < (plan a (window m (source a))).writes.length := by
          rw [width]
          unfold inside at hi
          omega
        simp [install, hi, List.getElem?_eq_getElem bound]
    · contradiction
  · contradiction

theorem snapshot {m : Memory} {d s n : Nat} {overlap : Bool} {e : Effect}
    (ok : evaluate m (.move d s n overlap) = some e) :
    e.result = .address d ∧ ∀ k, k < n → ∃ b,
      m (s+k) = .byte b ∧ install m (.move d s n overlap) e (d+k) = .byte b := by
  obtain ⟨_, rfl, src, dst⟩ := accesses ok
  refine ⟨rfl, ?_⟩
  intro k hk
  obtain ⟨b, got⟩ := src (s+k) (by simp [source, inside, hk])
  have out := (dst (d+k) (by simp [target, inside, hk])).2
  refine ⟨b, got, ?_⟩
  have snap : (window m ⟨s,n⟩)[d+k-d]? = some (.byte b) := by
    simp [window, hk, got]
  exact Option.some.inj (out.symm.trans snap)

def Agree (v : Visible) (m t : Memory) := ∀ i, v i = true → m i = t i

private theorem window_eq {v : Visible} {m t : Memory} {r : Region}
    (eq : Agree v m t) (ok : covered v r true = true) :
    window m r = window t r := by
  apply List.map_congr_left
  intro i hi
  have hi' := List.mem_range.mp hi
  exact eq _ ((covered_iff ..).mp ok _ (by unfold inside; omega))

theorem program_step {v : Visible} {m t : Memory} {a : Action}
    (eq : Agree v m t) (ok : permit v .program a = true) :
    evaluate m a = evaluate t a ∧
      ∀ e, Agree v (install m a e) (install t a e) := by
  obtain ⟨src, dst⟩ := Bool.and_eq_true_iff.mp ok
  constructor
  · unfold evaluate
    rw [window_eq eq src, window_eq eq dst]
  · intro e i hi
    simp only [install, eq i hi]

theorem probe_step {v : Visible} {a : Action} (ok : permit v .probe a = true)
    (m : Memory) (e : Effect) : Agree v m (install m a e) := by
  intro i hi
  have away : ¬ inside (target a) i := by
    intro h
    have := (covered_iff ..).mp ok i h
    simp [hi] at this
  simp [install, away]

def erase {α : Type} : List (Role × α) → List α
  | [] => []
  | (.program,x) :: xs => x :: erase xs
  | (.probe,_) :: xs => erase xs

def raw (m : Memory) : List Action → Option (Memory × List Effect)
  | [] => some (m,[])
  | a :: actions => do
    let e ← evaluate m a
    let (t, es) ← raw (install m a e) actions
    return (t, e :: es)

def run (v : Visible) (m : Memory) :
    List (Role × Action) → Option (Memory × List (Role × Effect))
  | [] => some (m,[])
  | (role,a) :: actions =>
    if permit v role a then do
      let e ← evaluate m a
      let (t, es) ← run v (install m a e) actions
      return (t, (role,e) :: es)
    else none

theorem reject_write {v : Visible} {m : Memory} {a : Action} {i : Nat}
    (hit : inside (target a) i) (visible : v i = true) (tail : List (Role × Action)) :
    run v m ((.probe,a) :: tail) = none := by
  have denied : permit v .probe a ≠ true := by
    intro ok
    have := (covered_iff ..).mp ok i hit
    simp [visible] at this
  rw [run, if_neg denied]

-- No converse is needed. An additional read can fault even if raw succeeds.
theorem preserved {v : Visible} {m t finish : Memory} {actions : List (Role × Action)}
    {effects : List (Role × Effect)} (eq : Agree v m t)
    (ok : run v t actions = some (finish, effects)) :
    ∃ final, raw m (erase actions) = some (final, erase effects) ∧ Agree v final finish := by
  induction actions generalizing m t effects with
  | nil =>
    simp [run] at ok
    obtain ⟨rfl, rfl⟩ := ok
    exact ⟨m, rfl, eq⟩
  | cons step rest ih =>
    obtain ⟨role,a⟩ := step
    rw [run] at ok
    split at ok
    · rename_i pass
      obtain ⟨e, read, tail⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨⟨u, es⟩, later, out⟩ := Option.bind_eq_some_iff.mp tail
      change some (u,(role,e) :: es) = some (finish,effects) at out
      cases out
      cases role with
      | program =>
        obtain ⟨same, after⟩ := program_step eq pass
        obtain ⟨final, played, framed⟩ := ih (after e) later
        exact ⟨final, by simp [erase, raw, same, read, played], framed⟩
      | probe =>
        have next : Agree v m (install t a e) :=
          fun i h => (eq i h).trans (probe_step pass t e i h)
        simp only [erase]
        exact ih next later
    · contradiction

private def live : Visible := fun i => decide (1 ≤ i ∧ i < 5)

private def initial : Memory
  | 0 => .byte 7
  | 1 => .byte 2
  | 2 => .byte 7
  | 3 => .byte 8
  | 4 => .uninit
  | _ => .freed

private def exampleSteps : List (Role × Action) :=
  [(.probe, .allocate 5 1), (.probe, .store 5 [99]),
   (.program, .move 2 1 3 true), (.probe, .load 2 4),
   (.program, .update 2 2 List.reverse true), (.probe, .release 5 1),
   (.program, .load 1 4), (.probe, .store 2 [])]

private def results (xs : List (Role × Action)) : Option (List Result) :=
  (run live initial xs).map fun pair => pair.2.map (fun item => item.2.result)

-- A one-byte overlap is enough to reject a probe, even a same-value
-- store. Extra reads may fail independently of the program's own reads.
theorem controls :
    results exampleSteps = some [.address 5, .bytes [99], .address 2,
      .bytes [2,7,8,99], .bytes [2,7], .unit, .bytes [2,7,2,8], .bytes []] ∧
    results [(.program,.load 1 3)] = some [.bytes [2,7,8]] ∧
    results [(.probe,.load 4 1), (.program,.load 1 3)] = none ∧
    results [(.probe,.allocate 5 1), (.probe,.load 5 1)] = none ∧
    results [(.probe,.store 1 [2])] = none ∧
    results [(.probe,.store 0 [7,2])] = none ∧
    results [(.probe,.move 4 1 1 true)] = none ∧
    results [(.probe,.update 1 1 id true)] = none ∧
    results [(.probe,.release 1 1)] = none ∧
    results [(.program,.move 2 1 3 false)] = none ∧
    results [(.program,.move 1 5 0 false)] = some [.address 1] ∧
    results [(.program,.update 4 1 id false)] = none ∧
    results [(.program,.update 1 1 (fun _ => []) false)] = none ∧
    results [(.program,.allocate 1 1)] = none ∧
    results [(.program,.release 1 1), (.program,.load 1 1)] = none ∧
    results [(.program,.release 1 1), (.program,.release 1 1)] = none ∧
    results [(.program,.release 1 1), (.program,.store 1 [2])] = none ∧
    results [(.probe,.allocate 5 1), (.probe,.store 5 [2]), (.program,.load 5 1)] = none ∧
    results [(.program,.release 1 1), (.program,.allocate 1 1),
             (.program,.store 1 [8]), (.program,.load 1 1)] =
      some [.unit, .address 1, .bytes [8], .bytes [8]] := by decide +kernel

run_cmd do
  checkNativeProofAxioms ``apart_iff
  checkNativeProofAxioms ``covered_iff
  checkNativeProofAxioms ``probe_apart
  checkNativeProofAxioms ``accesses
  checkNativeProofAxioms ``snapshot
  checkNativeProofAxioms ``program_step
  checkNativeProofAxioms ``probe_step
  checkNativeProofAxioms ``reject_write
  checkNativeProofAxioms ``preserved
  checkNativeProofAxioms ``controls

end NativeProof.LocalCFrame
