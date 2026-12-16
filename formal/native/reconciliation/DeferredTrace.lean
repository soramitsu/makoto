import DeferredSequence

/-!
Read the prefix ledger and both assertion arguments from the exact
memory where the physical sequence stopped. Relate the local count in
the assertion to the absolute position in an unchunked serial scan.
-/
namespace NiuePay.A64.Deferred.Trace
open NiuePay.Batch ColumnMemory ClosureFrame
open Path (lengths)
open DeltaStream (shape Report observe)
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

structure Evidence (x : Regs) (k : Nat) (parts : List (List Row)) (m : Memory)
    (report : Report) : Prop where
  nonzero : report.code ≠ 0
  record : RecordMemory.Represents m (sp x) report.totals
  pair : ∃ earlier part later, ∃ count expected : Word,
    parts = earlier ++ part :: later ∧
    count.toNat < part.length ∧ expected.toNat = part.length ∧
    report.accepted = k + earlier.flatten.length + count.toNat ∧
    Slots.readPair x m 96 = some (ClosureCalls.observe count (BitVec.ofNat 64 report.code)) ∧
    Slots.readPair x m 112 = some (expected, 0)

variable {x : Regs} {cols : Word} {b : Bases} {rows : List Row}
  {m entry : Memory} {t : Totals} {image : List Nat} {first slide : Word}
  {s : Setup} {cs : List ClosureCalls.Call}

private theorem prepend {parts : List (List Row)} {xs : List Row} {report : Report}
    {k : Nat} {out : Outcome Totals} (size : out.accepted.toNat = xs.length)
    (seen : Evidence x (k + out.accepted.toNat) parts m report) :
    Evidence x k (xs :: parts) m report := by
  obtain ⟨earlier,part,later,count,expected,rfl,lt,len,pos,actual,want⟩ := seen.pair
  refine ⟨seen.nonzero, seen.record, xs :: earlier, part, later, count, expected, rfl, lt, len, ?_,
    actual, want⟩
  rw [List.flatten_cons, List.length_append, pos, size, Nat.add_assoc k xs.length]

theorem stopped (p : View480.Private x cols b lengths)
    (st : Send.State x cols b rows entry m t) (stack : s.sp = sp x) (ref : s.x20 = cols)
    (bound : ∀ c ∈ cs, Path.Bound image first slide s c) (noise : Send.Noise) (k : Nat)
    (failed : Plan.invoke t (Path.chunks rows cs) = none) :
    ∃ last, Sequence.calls image first slide x s noise m cs = some (last,278) ∧
      Evidence x k (Path.chunks rows cs) last
        (observe t k (Path.chunks rows cs).flatten) := by
  induction cs generalizing m t k with
  | nil => contradiction
  | cons c cs ih =>
    let xs := selection rows c.lo c.hi
    have site := bound c List.mem_cons_self
    obtain ⟨out, next, run, sent, after, _, seen, needed⟩ :=
      Send.transfer p st stack ref site noise
    have lens : shape xs.length = sliceLengths (c.hi - c.lo) :=
      sliceLengths_eq st.source site.valid
    have good : (shape xs.length).valid := lens.symm ▸ sliceShape site.valid
    have size : xs.length = (shape xs.length).kind.toNat := by
      rw [lens]
      exact sliceSize st.source site.valid
    obtain ⟨o,h,post,_⟩ := Linked.batch (shape xs.length) t xs (fun _ => size)
    have post : BatchPost (shape xs.length) t xs out := (Option.some.inj (h.symm.trans run)) ▸ post
    have exactRows := (post.shape.resolve_left (fun bad => bad.1 good)).2
    change Plan.invoke t (xs :: Path.chunks rows cs) = none at failed
    rw [Plan.invoke, run] at failed
    simp only [bind, Option.bind_some] at failed
    change ∃ last, _ ∧ Evidence x k (xs :: Path.chunks rows cs) last
      (observe t k (xs :: Path.chunks rows cs).flatten)
    rw [Sequence.calls, sent]
    simp only [bind, Option.bind_some, List.flatten_cons, DeltaStream.extend exactRows]
    by_cases ok : out.accepted.toNat = xs.length ∧ out.code % 256 = 0
    · rw [if_pos ok] at failed
      rw [if_pos ok, if_pos ((Plan.tests post size).mp ok)]
      have tail := fun c' h' => bound c' (List.mem_cons_of_mem c h')
      obtain ⟨last, reached, details⟩ := ih after tail (k + out.accepted.toNat) failed
      exact ⟨last, reached, prepend (out := out) ok.1 details⟩
    · have refused := mt (Plan.tests post size).mpr ok
      rw [if_neg ok, if_neg refused]
      have lt := (post.refused refused (fun h => post.invalid.mp h good)).2.1
      have expected : c.expected.toNat = xs.length := by
        rw [site.count]
        exact (sliceSize st.source site.valid).symm
      exact ⟨next, rfl, refused, after.record, [], xs, Path.chunks rows cs, out.accepted, c.expected,
        rfl, (Nat.lt_of_lt_of_eq lt size.symm), expected, rfl, seen, needed⟩

#print axioms stopped
end NiuePay.A64.Deferred.Trace
