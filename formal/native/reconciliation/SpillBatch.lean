import SpillRun

/-!
One byte memory from the prologue through every fast or checked
iteration and the returning segment. Each reached row is fetched
from the memory left by the preceding instructions.
-/
namespace NiuePay.A64.Deferred.Spill
open NiuePay.Batch Bytes
open Output (Segment rowPath evaluate)
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

def rounds (ops : Bank) (x : Call) (n : Lengths) (s : Totals) (noise : Nat → Nat → Word) :
    Nat → Segment → Memory → Option Memory
  | fuel, p, m => do
    let next ← replay ops x n p.row noise 128 p.pc p.cpu m
    let stop ← Output.cut n p
    match stop with
    | .done _ => some next
    | .loop b i d =>
      match fuel with
      | 0 => none
      | left+1 =>
        if i < n.kind then
          let r ← Bytes.fetch next x i.toNat
          rounds ops x n s noise left (rowPath s b i d r) next
        else none

def execute (m : Memory) (x : Call) (n : Lengths) (s : Totals) (saved : Nat → Word)
    (noise : Nat → Nat → Word) : Option Memory :=
  rounds (bank m x saved n) x n s noise n.kind.toNat (Output.start s) m

variable {e : Env} {m initial : Memory} {n : Lengths} {s d : Totals} {p : Segment}
  {i : Word} {b : Bool} {r : Row} {fuel : Nat} {out : Outcome Totals}

def Ready (n : Lengths) (s : Totals) (fuel : Nat) (p : Segment) : Prop :=
  ∀ cut, Output.cut n p = some cut →
    evaluate n p = some (pack s cut) ∧
    ∀ f j t, cut = .loop f j t → j.toNat + fuel = n.kind.toNat

private theorem beginReady (n : Lengths) (s : Totals) :
    Ready n s n.kind.toNat (Output.start s) := by
  intro c h
  change Linked.entry n s = some c at h
  rw [Linked.start] at h
  cases Option.some.inj h
  refine ⟨entryEq n s, ?_⟩
  intro f j t eq
  unfold entrySpec at eq
  split at eq <;> try contradiction
  split at eq <;> try contradiction
  split at eq <;> cases eq <;> simp

private theorem nextReady (size : i.toNat + (fuel+1) = n.kind.toNat)
    (s d : Totals) (r : Row) (b : Bool) : Ready n s fuel (rowPath s b i d r) := by
  have lt : i < n.kind := BitVec.lt_def.mpr (by omega)
  have more : (i+1).toNat + fuel = n.kind.toNat := by
    have top := n.kind.isLt
    rw [BitVec.toNat_add, show (1 : Word).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
    omega
  intro c h
  cases b
  · change Linked.slow n d i r = some c at h
    rw [Linked.checked _ _ _ _ lt] at h
    cases Option.some.inj h
    change slowPath code n d i r = _ ∧ _
    rw [slowEq]
    unfold slowSpec
    cases step d r
    simp only
    split
    · split <;> exact ⟨rfl, by intros; first | contradiction | (rename_i eq; cases eq; exact more)⟩
    · exact ⟨rfl, by intros; contradiction⟩
  · change Linked.fast n s d i r = some c at h
    rw [Linked.guarded _ _ _ _ _ lt] at h
    cases Option.some.inj h
    refine ⟨fastEq n s d i r, ?_⟩
    intro f j t eq
    unfold fastSpec at eq
    split at eq <;> try contradiction
    split at eq <;> try contradiction
    cases eq
    exact more

private theorem rowCut (n : Lengths) (s : Totals) (b : Bool) (i : Word) (d : Totals) (r : Row) :
    Output.cut n (rowPath s b i d r) =
      if b then Linked.fast n s d i r else Linked.slow n d i r := by
  cases b <;> rfl

theorem paths (base : View initial e.call e.slice) (kind : n.kind = e.slice.count)
    (start : p.pc ≤ 346) (view : View m e.call e.slice) (stack : Holds e n m p.cpu)
    (record : Stores.Represents m e.call n p.cpu) (ready : Ready n s fuel p)
    (actual : walk Linked.fast Linked.slow n s (fun j => Bytes.fetch initial e.call j)
      fuel (Output.cut n p) = some out) (noise : Nat → Nat → Word) :
    ∃ last, rounds (access e n) e.call n s noise fuel p m = some last ∧
      (readOpening last e.call = some out.totals ∧ Saved e.call last e.saved) ∧ Writes m last e.call := by
  induction fuel using Nat.strongRecOn generalizing p m with
  | ind fuel ih =>
    rw [rounds]
    cases h : Output.cut n p with
    | none => rw [h, walk] at actual; contradiction
    | some c =>
      obtain ⟨eq, counted⟩ := ready c h
      obtain ⟨next, ran, result, writes⟩ :=
        segment (row := p.row) (fuel := 128) (pc := p.pc) (Suffix.start start _) view stack record noise eq
      rw [ran]
      simp only [bind, Option.bind_some]
      cases c with
      | done t =>
        rw [h, walk] at actual
        cases Option.some.inj actual
        exact ⟨next, rfl, result, writes⟩
      | loop b i d =>
        cases fuel with
        | zero => rw [h, walk] at actual; contradiction
        | succ fuel =>
          rw [h, walk] at actual
          have size := counted b i d rfl
          have lt : i < n.kind := BitVec.lt_def.mpr (by omega)
          have bound : i.toNat < e.slice.count.toNat := by rw [← kind]; omega
          have nextView := afterWrites view writes
          have same : Bytes.fetch next e.call i.toNat = Bytes.fetch initial e.call i.toNat :=
            (selectedRow nextView i.toNat bound).trans (selectedRow base i.toNat bound).symm
          cases hr : Bytes.fetch initial e.call i.toNat with
          | none => rw [hr] at actual; contradiction
          | some r =>
            rw [hr] at actual
            have held : Holds e n next (rowPath s b i d r).cpu := by
              cases b <;> exact result
            have updated : Stores.Represents next e.call n (rowPath s b i d r).cpu := by
              cases b <;> exact Stores.atLoop _ _ _ _ _ _ _ _
            obtain ⟨last, later, final, away⟩ := ih fuel (Nat.lt_succ_self _)
              (by cases b <;> simp [rowPath]) nextView held updated (nextReady size s d r b)
              (by rw [rowCut]; exact actual)
            refine ⟨last, ?_, final, chain (e := e) writes away⟩
            simp only [if_pos lt, same, hr, Option.bind_some, later]

theorem batch {v : Slice} {x : Call} (view : View m x v) (opening : Bytes.Opening m x s)
    (actual : Bytes.run Linked.entry Linked.fast Linked.slow m x s (fun _ => m) = some out)
    (saved : Nat → Word) (noise : Nat → Nat → Word) :
    ∃ post, execute m x (lengths v.count) s saved noise = some post ∧
      (readOpening post x = some out.totals ∧ Saved x post saved) ∧ Writes m post x := by
  let e : Env := ⟨x,v,saved⟩
  have stack : Holds e (lengths v.count) m (abi s) := by
    intro k a h w hw
    contradiction
  rw [execute, capturedEq (e := e) view]
  apply paths (e := e) view rfl (by simp [Output.start]) view stack (Stores.initial opening _) (beginReady _ _)
  simpa [Bytes.run, lengthsEq view, pointersEq view, openingEq view opening] using actual

#print axioms paths
#print axioms batch
end NiuePay.A64.Deferred.Spill
