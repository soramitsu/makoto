import LocalWireReader
import PlainDecision

/-!
Reconstruct plain.search from the generated search's own operand cells.
Q and each P or R consume one clock in the capture. T, S, C and E use
that same count of argument grants. R repeats the offset because the
C observer reports both the requested index and the reached index.
-/
namespace NativeProof.LocalSearchWire
open PlainTrace (Frame Sample Cell)
open PlainPlan (Use)
open PlainDecision (recorded expected casesBefore result choices)
open LocalWire (Rows Row Kind field kind)
open LocalWire.Atom (num)
open LocalWireTransfer (record)
open LocalWireLookup (vector)

-- Follow the pre-call uses in order. In addition to the expected
-- bytes and indices, retain the descriptor seen by C for later R rows.
def aligned (f : Frame) : Option (Nat × Cell) → List Use → List Sample → Bool
  | _, [], [] => true
  | _, .probe i _ :: us, .probe p n c j d :: ss =>
    decide (i = j ∧ i < n ∧ p = f.selected.ptr ∧ n = f.selected.len ∧
      c = f.selected.cap ∧ d.addr = p + 48*i ∧ d.len = d.cap) &&
    aligned f (some (i,d)) us ss
  | active, .read pos _ i value :: us, .read d j b :: ss =>
    let same := match pos with
      | none => decide (d = f.query)
      | some k => decide (active = some (k,d))
    same && decide (i = j ∧ i < d.len ∧ value = b ∧ 0 ≤ b ∧ b < 256) &&
    aligned f active us ss
  | _, _, _ => false

def ready (p : PlainPlan.Row) (f : Frame) :=
  decide (f.ticks = List.replicate (1 + f.data.length) p.purchases.length ∧
    f.query.len = f.query.cap ∧ f.selected.addr = f.table + 24*p.slot ∧
    f.selected.len = p.len ∧ f.selected.cap = p.cap) &&
  aligned f none p.uses f.data

def emit (n t : Nat) (f : Frame) : Sample → Rows
  | .probe p len cap i d =>
    [record 80 n t [num f.selected.addr, num p, num len, num cap, num i],
     record 67 n t (vector d.addr d ++ vector f.query.addr f.query)]
  | .read d j b => [record 82 n t (vector d.addr d ++ [num j, num j, num b.toNat])]

def call (n t : Nat) (f : Frame) (a : Option Nat) : Rows :=
  [record 84 n t [num f.table, num f.query.addr],
   record 81 n t (vector f.query.addr f.query)] ++
  (f.data.take f.query.len).flatMap (emit n t f) ++
  [record 83 n t (vector f.selected.addr f.selected ++ [num f.query.addr])] ++
  (f.data.drop f.query.len).flatMap (emit n t f) ++
  [record 69 n t [num (if a.isSome then 1 else 0), num (a.getD 0)]]

def walk (n : Nat) : List PlainPlan.Row → List Frame → List (Option Nat) → Option Rows
  | [], [], [] => some []
  | p :: ps, f :: fs, a :: as =>
    if ready p f then
      (walk (n+1) ps fs as).map (call n p.purchases.length f a ++ ·)
    else none
  | _, _, _ => none

def search (frames : List Frame) (answers : List (Option Nat)) : Option Rows :=
  if frames.map recorded = casesBefore.map expected ∧ answers = choices then
    walk 1 PlainPlan.rows frames answers
  else none

def infer : LocalFrame.Row → List Kind
  | [84] :: _ | [69] :: _ => .tag :: List.replicate 4 .num  -- T E
  | [81] :: _ => .tag :: List.replicate 6 .num              -- Q
  | [83] :: _ | [80] :: _ => .tag :: List.replicate 7 .num  -- S P
  | [82] :: _ => .tag :: List.replicate 9 .num              -- R
  | [67] :: _ => .tag :: List.replicate 10 .num             -- C
  | _ => []

variable {frames : List Frame} {answers : List (Option Nat)} {rs : Rows}

theorem decisions (h : search frames answers = some rs) :
    (frames.map recorded).map result = answers.map some ∧
    (frames.map recorded).map result = casesBefore.map (fun x => SearchC.locate x.1 x.2) := by
  unfold search at h
  split at h
  · rename_i ok
    exact PlainDecision.observed ok.1 ok.2
  · contradiction

private def Shaped (xs : Rows) := ∀ r ∈ xs, infer (r.map field) = r.map kind

private theorem emitShape (n t : Nat) (f : Frame) (ss : List Sample) :
    Shaped (ss.flatMap (emit n t f)) := by
  intro r hr
  obtain ⟨s, _, hit⟩ := List.mem_flatMap.mp hr
  cases s <;> simp only [emit, List.mem_cons, List.not_mem_nil, or_false] at hit
  · rcases hit with rfl | rfl <;> rfl
  · subst r
    rfl

private theorem callShape (n t : Nat) (f : Frame) (a : Option Nat) :
    Shaped (call n t f a) := by
  intro r hr
  simp only [call, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with ((((rfl | rfl) | hash) | rfl) | probe) | rfl
  · rfl
  · rfl
  · exact emitShape _ _ _ _ _ hash
  · rfl
  · exact emitShape _ _ _ _ _ probe
  · rfl

private def records : List Use → Nat
  | [] => 0
  | .probe .. :: us => 2 + records us
  | .read .. :: us => 1 + records us

private theorem emitCount (n t : Nat) (f : Frame) {us : List Use} {ss : List Sample}
    {active : Option (Nat × Cell)} (ok : aligned f active us ss = true) :
    (ss.flatMap (emit n t f)).length = records us := by
  induction us generalizing active ss with
  | nil => cases ss <;> first | rfl | contradiction
  | cons u us ih =>
    cases ss with
    | nil => cases u <;> contradiction
    | cons s ss =>
      cases u <;> cases s <;> try contradiction
      all_goals
        have tail := ih (Bool.and_eq_true_iff.mp ok).2
        rw [List.flatMap_cons, List.length_append, tail]
        rfl

private def total (ps : List PlainPlan.Row) := (ps.map fun p => 4 + records p.uses).sum

private theorem walked {n : Nat} {ps : List PlainPlan.Row}
    (ok : walk n ps frames answers = some rs) : Shaped rs ∧ rs.length = total ps := by
  induction n, ps, frames, answers using walk.induct generalizing rs with
  | case1 =>
    rw [walk] at ok
    cases ok
    simp [Shaped, total]
  | case2 n p ps f fs a as valid ih =>
    rw [walk, if_pos valid] at ok
    obtain ⟨later, next, rfl⟩ := Option.map_eq_some_iff.mp ok
    obtain ⟨shape, size⟩ := ih next
    constructor
    · intro r hr
      rcases List.mem_append.mp hr with h | h
      · exact callShape _ _ _ _ _ h
      · exact shape _ h
    · have data := emitCount n p.purchases.length f (Bool.and_eq_true_iff.mp valid).2
      rw [← List.take_append_drop f.query.len f.data, List.flatMap_append,
        List.length_append] at data
      simp only [call, List.length_append, size, List.length_cons, List.length_nil,
        total, List.map_cons, List.sum_cons]
      omega
  | case3 =>
    rw [walk, if_neg (by assumption)] at ok
    contradiction
  | case4 =>
    rw [walk] at ok
    · contradiction
    · assumption
    · assumption

theorem shape (h : search frames answers = some rs) :
    ∀ r ∈ rs, infer (r.map field) = r.map kind := by
  unfold search at h
  split at h
  · exact (walked h).1
  · contradiction

theorem count (h : search frames answers = some rs) : rs.length = 388 := by
  unfold search at h
  split at h
  · rw [(walked h).2]
    decide +kernel
  · contradiction

theorem controls :
    let q : Cell := ⟨128,256,1,1⟩
    let f : Frame := ⟨16,q,⟨40,0,0,0⟩,[1,1],[.read q 0 5]⟩
    let p : PlainPlan.Row := ⟨1,1,0,0,0,[(1,1)],[.read none 1 0 5]⟩
    (walk 1 [p] [f] [none]).isSome ∧
    (walk 1 [p] [f] []).isNone ∧ (walk 1 [p] [f] [none,none]).isNone ∧
    !ready p {f with ticks := [1]} ∧ !ready p {f with ticks := [1,1,1]} ∧
    !ready p {f with ticks := [1,2]} ∧ !ready p {f with data := [.read q 1 5]} ∧
    !ready p {f with data := [.probe 0 0 0 0 q]} ∧
    !aligned f none [.read none 1 0 (-1)] [.read q 0 (-1)] ∧
    !aligned f none [.read none 1 0 256] [.read q 0 256] := by decide +kernel

run_cmd do
  checkNativeProofAxioms ``decisions
  checkNativeProofAxioms ``shape
  checkNativeProofAxioms ``count
  checkNativeProofAxioms ``controls

end NativeProof.LocalSearchWire
