import LocalOutput

/-!
The observer keeps a separate unfinished line for each file. Model
one byte at a time, in the order received by output_record. The
journal plus the pending bytes account for every byte even before
the files close. This is a model of successful writes. It assumes
the destination and bytes delivered by the C wrappers.
-/
namespace NativeProof.LocalOutputBuffer
open LocalTransport (codes)
open LocalWireBytes (pack unpack)

abbrev Event := Nat × Nat

structure State where
  pending : Nat → List Nat
  journal : List Nat

def empty : State := ⟨fun _ => [], []⟩

def write (s : State) (e : Event) : State :=
  let (d, b) := e
  if b = 10 then
    ⟨fun i => if d = i then [] else s.pending i,
      s.journal ++ (d :: s.pending d ++ [10])⟩
  else
    ⟨fun i => if d = i then s.pending d ++ [b] else s.pending i, s.journal⟩

def observe (es : List Event) := es.foldl write empty

def sent (d : Nat) (es : List Event) :=
  es.flatMap fun e => if e.1 = d then [e.2] else []

def endings (es : List Event) :=
  es.flatMap fun e => if e.2 = 10 then [e.1] else []

def selected (d : Nat) (ns : List Nat) : List Nat :=
  ns.flatMap fun n => if n % 256 = d then LocalWireBytes.unpack (n / 256) else []

def allowed (e : Event) := e.1 < 256 ∧ e.1 ≠ 10 ∧ e.2 < 256

private theorem line (xs rest : List Nat) (ok : 10 ∉ xs) :
    codes ((xs ++ [10]) ++ rest) = pack (xs ++ [10]) :: codes rest := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    simp only [List.mem_cons, not_or] at ok
    simp only [List.cons_append, pack]
    change (if b = 10 then 266 :: codes ((xs ++ [10]) ++ rest) else
      match codes ((xs ++ [10]) ++ rest) with
      | [] => [b + 256]
      | n :: ns => (b + 256*n) :: ns) = _
    rw [if_neg (Ne.symm ok.1), ih ok.2]

private structure Accounted (es : List Event) (s : State) : Prop where
  boundary : ∀ bs, codes (s.journal ++ bs) = codes s.journal ++ codes bs
  fragment : ∀ i, 10 ∉ s.pending i ∧ ∀ b ∈ s.pending i, b < 256
  order : (codes s.journal).map (· % 256) = endings es
  content : ∀ i, selected i (codes s.journal) ++ s.pending i = sent i es

private theorem appended {xs : List Nat} {b : Nat} (fit : ∀ c ∈ xs, c < 256)
    (last : b < 256) : ∀ c ∈ xs ++ [b], c < 256 := by
  intro c mem
  rcases List.mem_append.mp mem with prior | endByte
  · exact fit c prior
  · rw [List.mem_singleton.mp endByte]
    exact last

private theorem advance {es : List Event} {s : State} (h : Accounted es s)
    (e : Event) (ok : allowed e) : Accounted (es ++ [e]) (write s e) := by
  obtain ⟨d,b⟩ := e
  obtain ⟨small, safe, byte⟩ : d < 256 ∧ d ≠ 10 ∧ b < 256 := ok
  by_cases lf : b = 10
  · subst b
    let word := pack (s.pending d ++ [10])
    have low : (d + 256 * word) % 256 = d := by omega
    have high : (d + 256 * word) / 256 = word := by omega
    have payload : unpack word = s.pending d ++ [10] := by
      exact LocalWireBytes.recover (appended (h.fragment d).2 byte)
    have more (bs : List Nat) :
        codes (((d :: s.pending d) ++ [10]) ++ bs) = (d + 256*word) :: codes bs := by
      exact line _ _ (by simp [Ne.symm safe, (h.fragment d).1])
    have logged : codes (s.journal ++ ((d :: s.pending d) ++ [10])) =
        codes s.journal ++ [d + 256*word] := by
      rw [h.boundary]
      simpa using congrArg (List.append (codes s.journal)) (more [])
    simp only [write, if_true]
    constructor
    · intro bs
      rw [List.append_assoc, h.boundary, more, logged, List.append_assoc]
      rfl
    · intro i
      by_cases hi : d = i
      · simp [hi]
      · simpa only [if_neg hi] using h.fragment i
    · rw [logged, List.map_append, h.order]
      simp [endings, low]
    · intro i
      rw [logged]
      have prior := h.content i
      by_cases hi : d = i
      · subst i
        simpa [selected, sent, low, high, payload] using
          congrArg (fun xs => xs ++ [10]) prior
      · simpa [selected, sent, low, hi] using prior
  · simp only [write, if_neg lf]
    constructor
    · exact h.boundary
    · intro i
      by_cases hi : d = i
      · subst i
        simp only [if_true]
        exact ⟨by simp [(h.fragment d).1, Ne.symm lf], appended (h.fragment d).2 byte⟩
      · simpa only [if_neg hi] using h.fragment i
    · rw [h.order]
      simp [endings, lf]
    · intro i
      have prior := h.content i
      by_cases hi : d = i
      · subst i
        simpa [sent] using congrArg (fun xs => xs ++ [b]) prior
      · simpa [sent, hi] using prior

private theorem run {es : List Event} {s : State} (h : Accounted es s)
    (xs : List Event) (ok : ∀ e ∈ xs, allowed e) :
    Accounted (es ++ xs) (xs.foldl write s) := by
  induction xs generalizing es s with
  | nil => simpa using h
  | cons e xs ih =>
    simpa using ih (advance h e (ok _ List.mem_cons_self))
      (fun x hx => ok x (List.mem_cons_of_mem _ hx))

private theorem exactRun {es : List Event} (ok : ∀ e ∈ es, allowed e) :
    Accounted es (observe es) := by
  have initial : Accounted [] empty := by
    constructor
    · intro bs; rfl
    · intro i; simp [empty]
    · rfl
    · intro i; rfl
  simpa [observe] using run initial es ok

theorem prefixes {es : List Event} (ok : ∀ e ∈ es, allowed e) :
    (codes (observe es).journal).map (· % 256) = endings es ∧
    ∀ i, selected i (codes (observe es).journal) ++ (observe es).pending i = sent i es :=
  ⟨(exactRun ok).order, (exactRun ok).content⟩

def file (d : Nat) (f : LocalProcess.Files) : List Nat :=
  match d with
  | 65 => f.arena
  | 80 => f.search
  | 82 => f.reply
  | 84 => f.shared
  | 76 => f.lookup
  | _ => []

private theorem projectLine (n : Nat) (ns : List Nat) :
    LocalOutputTrace.project (n :: ns) =
      let f := LocalOutputTrace.project ns
      let x := n / 256
      match n % 256 with
      | 65 => { f with arena := x :: f.arena }
      | 80 => { f with search := x :: f.search }
      | 82 => { f with reply := x :: f.reply }
      | 84 => { f with shared := x :: f.shared }
      | 76 => { f with lookup := x :: f.lookup }
      | _ => f := by rfl

private theorem projection (d : Nat) (valid : d ∈ [65,80,82,84,76]) (ns : List Nat) :
    selected d ns = LocalWire.bytes (file d (LocalOutputTrace.project ns)) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at valid
  induction ns with
  | nil => rcases valid with rfl | rfl | rfl | rfl | rfl <;> rfl
  | cons n ns ih =>
    rw [show selected d (n :: ns) = (if n % 256 = d then LocalWireBytes.unpack (n / 256) else []) ++
      selected d ns from List.flatMap_cons, ih, projectLine]
    dsimp only
    symm
    split <;> rcases valid with rfl | rfl | rfl | rfl | rfl <;>
      simp_all [file, LocalWire.bytes]

theorem completed {es : List Event} {f : LocalProcess.Files} {r : LocalProcess.Run}
    (ok : ∀ e ∈ es, allowed e)
    (closed : ∀ d, (observe es).pending d = [])
    (seen : LocalOutput.Verified (codes (observe es).journal) f r) :
    endings es = LocalOutputPlan.schedule r.base.isSome ∧
    ∀ d ∈ [65,80,82,84,76], sent d es = LocalWire.bytes (file d f) := by
  obtain ⟨order, content⟩ := prefixes ok
  refine ⟨order.symm.trans seen.order, ?_⟩
  intro d valid
  rw [← content d, closed, List.append_nil, projection d valid, seen.delivered]

-- An owner line can begin first and finish last. A trailing zero
-- stays in the unfinished reply until the next LF.
theorem controls :
    let es := [(65,120), (82,121), (82,10), (65,10), (82,0)]
    (observe es).journal = [82,121,10,65,120,10] ∧
    (observe es).pending 82 = [0] ∧
    sent 82 es = [121,10,0] ∧ endings es = [82,65] := by decide +kernel

run_cmd do
  checkNativeProofAxioms ``prefixes
  checkNativeProofAxioms ``completed
  checkNativeProofAxioms ``controls

end NativeProof.LocalOutputBuffer
