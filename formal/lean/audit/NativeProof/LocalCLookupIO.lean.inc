import LocalCGuardLog

/-!
The private prefix of a lookup call has two destinations. The marker
goes to the transfer file, including its own newline. The lead and
remaining fields go to the lookup file. Each formatted call is checked
separately. A struct return following that prefix still performs the
original program load, even when every field has been sampled already.
-/
namespace NativeProof.LocalCLookupIO
open LocalCFrame (Memory Visible Effect covered evaluate install window)
open LocalCEvaluation (Tree Eval Files Policy Inserts Ready chain)
open LocalCMove (Public Readable)
open LocalCImages (Certified Code textOut)
open LocalCGuardLog (Lookup marker lead marked send effect)
open LocalCTransferLog (Clock)
open LocalCPrint (Allowed limit output positive checkedStep)
open LocalStdioForward (Piece)

variable {α β : Type} {v : Visible} {p : Policy} {m u : Memory} {f g h : Files}
  {a b : Code} {t r : Tree α} {x : α} {es : List LocalCEvaluation.Event}
  {ps : List Piece} {d : Nat} {c : Clock} {live : Bool} {tag : Int}

def seq (a b : Code) := chain (fun _ => b) a

theorem prefixInserts (ha : Inserts v (.done ()) a) (hb : Inserts v t r) :
    Inserts v t (chain (fun _ => r) a) :=
  LocalCEvaluation.sequence (k := fun _ => t) (l := fun _ => r) ha (fun _ => hb)

theorem appendEval {y : β} {q : Tree β} {k : β → Tree α} {j : Memory}
    {ns : List LocalCEvaluation.Event} (left : Eval p q m f y j g ns)
    (right : Eval p (k y) j g x u h es) :
    Eval p (chain k q) m f x u h (ns ++ es) := by
  induction left with
  | done => exact right
  | access got _ ih => rw [chain]; exact .access got (ih right)
  | probe got _ ih => rw [chain]; exact .probe got (ih right)
  | send got _ ih => rw [chain]; exact .send got (ih right)
  | forward got _ ih => rw [chain]; exact .forward got (ih right)
  | log got _ ih => rw [chain]; exact .log got (ih right)

theorem prefixEval (ha : Certified v p m f a g) (hb : Eval p r m g x u h es) :
    Eval p (chain (fun _ => r) a) m f x u h es :=
  appendEval (k := fun _ => r) ha.run hb

theorem seqInserts (ha : Inserts v (.done ()) a) (hb : Inserts v (.done ()) b) :
    Inserts v (.done ()) (seq a b) := prefixInserts ha hb

theorem seqSafe (ha : Certified v p m f a g) (hb : Certified v p m g b h) :
    Certified v p m f (seq a b) h :=
  let added := seqInserts ha.inserted hb.inserted
  let ran := prefixEval ha hb.run
  ⟨added, LocalCEvaluation.necessary added ran, ran⟩

def printAt (d : Nat) (ps : List Piece) : Code :=
  .log d (.formatted ps) (some (output ps).length) (some (output ps)) true (positive (.done ()))

def endLine (d : Nat) : Code :=
  .log d (.putc 10) (some 10) none true fun ans =>
    match ans with
    | .value _ => .done ()
    | .success => .stop

def afterLF (p : Policy) (f : Files) (d : Nat) :=
  LocalCEvaluation.put f d (LocalStdioEffects.write true p (f d) [10])

def issue := printAt 5
def lf := endLine 5
def next (p : Policy) (f : Files) := afterLF p f 5

def site (c : Clock) (live : Bool) (tag : Int) : Code :=
  if c.inside = false ∧ c.row ≠ 0 ∧ c.row ≤ 35 ∧ live = true then
    if c.opened = false ∧ c.row ≠ 0 ∧ c.row ≤ 35+1 then
      seq (printAt 4 (marker c tag)) (seq (endLine 4) (issue (lead c tag)))
    else .stop
  else .stop

private theorem prints (priv : 4 ≤ d) : Inserts v (.done ()) (printAt d ps) := by
  apply Inserts.log priv
  intro ans
  cases ans with
  | success => exact .stop
  | value n =>
    rw [positive]
    split
    · exact .done
    · exact .stop

private theorem newline (priv : 4 ≤ d) : Inserts v (.done ()) (endLine d) :=
  .log priv fun ans => by cases ans <;> first | exact .stop | exact .done

theorem issueInserts : Inserts v (.done ()) (issue ps) := prints (by decide)
theorem lfInserts : Inserts v (.done ()) lf := newline (by decide)
theorem siteInserts : Inserts v (.done ()) (site c live tag) := by
  rw [site]
  split
  · split
    · exact seqInserts (prints (by decide)) (seqInserts (newline (by decide)) issueInserts)
    · exact .stop
  · exact .stop

private theorem printed (v : Visible) (p : Policy) (m : Memory) (f : Files)
    (priv : 4 ≤ d) (nonempty : ps ≠ []) (allowed : ∀ y ∈ ps, Allowed y)
    (fits : limit ps < 4096) :
    Certified v p m f (printAt d ps) (send p f d ps) := by
  obtain ⟨bytes, lo, hi⟩ := LocalCPrint.format allowed
  have pos := Nat.lt_of_lt_of_le (List.length_pos_iff.mpr nonempty) lo
  refine ⟨prints priv, LocalCPrint.readyPositive nonempty allowed fits True.intro, ?_⟩
  apply Eval.log (checkedStep p (f d) (.formatted bytes (Nat.lt_of_le_of_lt hi fits)))
  rw [positive, if_pos pos]
  exact .done

private theorem ended (v : Visible) (p : Policy) (m : Memory) (f : Files) (priv : 4 ≤ d) :
    Certified v p m f (endLine d) (afterLF p f d) :=
  ⟨newline priv, LocalCPrint.readyLog (.putc 10) True.intro, .log (checkedStep p (f d) (.putc 10)) .done⟩

theorem issueSafe (v : Visible) (p : Policy) (m : Memory) (f : Files)
    (nonempty : ps ≠ []) (allowed : ∀ y ∈ ps, Allowed y) (fits : limit ps < 4096) :
    Certified v p m f (issue ps) (send p f 5 ps) :=
  printed v p m f (by decide) nonempty allowed fits

theorem lfSafe (v : Visible) (p : Policy) (m : Memory) (f : Files) :
    Certified v p m f lf (next p f) := ended v p m f (by decide)

theorem siteSafe (v : Visible) (p : Policy) (m : Memory) (f : Files)
    (ok : Lookup c live) (tag : Int) :
    Certified v p m f (site c live tag) (marked p f c tag) := by
  have row := ok.row
  have count := ok.clock.count
  have lo := Nat.ne_of_gt ok.clock.rowLo
  rw [site, if_pos ⟨ok.outside, lo, row, ok.opened⟩, if_pos ⟨ok.clock.closed, lo, ok.clock.rowHi⟩]
  apply seqSafe (printed v p m f (by decide) (by simp [marker]) _ _)
  · apply seqSafe (ended v p m _ (by decide))
    apply issueSafe
    · simp [lead]
    · simp [lead, Allowed]; omega
    · change 43 < 4096
      decide
  · simp [marker, Allowed]; omega
  · change 45 < 4096
    decide

def aggregate (addr : Nat) : Tree Effect := .access (.load addr 24) .done

theorem load {addr n : Nat} (live : Readable m addr n) :
    evaluate m (.load addr n) = some (effect m addr n) ∧
    install m (.load addr n) (effect m addr n) = m := by
  have all : (window m ⟨addr,n⟩).all LocalCFrame.initialized = true := by
    apply List.all_eq_true.mpr
    intro cell hc
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc
    obtain ⟨_, found⟩ := live i (List.mem_range.mp hi)
    simp [found, LocalCFrame.initialized]
  constructor
  · simp [evaluate, LocalCFrame.source, LocalCFrame.target, LocalCFrame.legal, effect, all,
      LocalCFrame.plan]
    simp [window]
  · funext i
    simp [install, LocalCFrame.target, LocalCFrame.inside]

theorem publicLoad {addr n : Nat} (pub : Public v addr n) :
    LocalCFrame.permit v .program (.load addr n) = true := by
  have exposed : covered v ⟨addr,n⟩ true = true := by
    simp [covered, List.all_eq_true, Public] at *
    exact pub
  exact Bool.and_eq_true_iff.mpr ⟨exposed,rfl⟩

theorem aggregateSafe (p : Policy) (f : Files) {addr : Nat}
    (pub : Public v addr 24) (live : Readable m addr 24)
    {code : Code} (diag : Certified v p m f code g) :
    let e := effect m addr 24
    let result := chain (fun _ => aggregate addr) code
    Inserts v (aggregate addr) result ∧ Ready p result m f ∧
    Eval p (aggregate addr) m f e m f [.access (.load addr 24) e] ∧
    Eval p result m f e m g [.access (.load addr 24) e] := by
  have retained := publicLoad pub
  have added := prefixInserts diag.inserted (t := aggregate addr) (r := aggregate addr)
    (.access retained fun _ => .done)
  have run : ∀ io, Eval p (aggregate addr) m io (effect m addr 24) m io
      [.access (.load addr 24) (effect m addr 24)] := by
    intro io
    apply Eval.access (load live).1
    rw [(load live).2]
    exact .done
  have measured := prefixEval diag (run g)
  exact ⟨added, LocalCEvaluation.necessary added measured, run f, measured⟩

run_cmd do
  checkNativeProofAxioms ``prefixInserts
  checkNativeProofAxioms ``appendEval
  checkNativeProofAxioms ``prefixEval
  checkNativeProofAxioms ``seqInserts
  checkNativeProofAxioms ``seqSafe
  checkNativeProofAxioms ``issueInserts
  checkNativeProofAxioms ``lfInserts
  checkNativeProofAxioms ``siteInserts
  checkNativeProofAxioms ``issueSafe
  checkNativeProofAxioms ``lfSafe
  checkNativeProofAxioms ``siteSafe
  checkNativeProofAxioms ``load
  checkNativeProofAxioms ``publicLoad
  checkNativeProofAxioms ``aggregateSafe

end NativeProof.LocalCLookupIO
