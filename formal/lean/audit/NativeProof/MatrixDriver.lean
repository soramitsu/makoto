import audit.NativeProof.MatrixRows
import audit.NativeProof.MatrixTransport
import audit.NativeProof.Logic

namespace NativeProof.MatrixDriver
open CoreExec MatrixWire
open Comparison (Scratch)
open MatrixFold (Bucket)
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000

/-- Sufficient path fuel for the independent Core evaluator. The production
Makoto runtime uses its own limits; the proof quantifies over extra fuel. -/
def allowance (m : Input) := 80*rows m+600

private theorem boundWords {s : Bucket} {m : Input} (b : MatrixUpdate.bounded s (rows m)) :
    s.a<2^64 ∧ s.b<2^64 := by
  have h := rows_bound m
  have p := b.1
  have n := b.2
  omega

private theorem column (p : Nat → Option Fn) (aid pid gid : Nat)
    (fn : p pid=some (Product.compiled aid)) (adder : p aid=some Addition.compiled)
    (cmp : p gid=some Comparison.compiled) {m : Input} (j : MatrixLoops.Column m) (fuel : Nat)
    (budget : allowance m ≤ fuel) (s : Scratch) (tail : List Stmt)
    (ok : Matrix.result p fuel (MatrixLoops.outer m (MatrixLoops.col j) s)
      (Matrix.columnLoop aid pid gid :: tail) = some (.flag true)) :
    let c := MatrixLoops.col j
    MatrixColumn.valid c (subtotal false (full m) c) (subtotal true (full m) c) ∧
    ∃ f ts, fuel ≤ f+allowance m ∧ f < fuel ∧
      Matrix.result p f (MatrixLoops.outer m (c+1) ts) (Matrix.columnLoop aid pid gid :: tail) = some (.flag true) := by
  let c := MatrixLoops.col j
  have base : 600+80*rows m ≤ fuel := by simpa [allowance,Nat.add_comm] using budget
  rw [show fuel=fuel-9+9 by omega,MatrixLoops.column_begin] at ok
  let cont := Matrix.checkColumn aid gid ++ Matrix.nextCol ++ Matrix.columnLoop aid pid gid :: tail
  have emptyBounds : MatrixUpdate.bounded MatrixFold.empty 0 := ⟨Nat.le_refl _,Nat.le_refl _⟩
  have emptyOK : MatrixUpdate.consistent MatrixFold.empty := fun _ => ⟨rfl,rfl⟩
  obtain ⟨f,t,ts,length,upper,valid,history,stays,atEnd⟩ :=
    MatrixRows.all_rows p pid aid fn adder m c 0 (rows m) j.inside (by omega) MatrixFold.empty
      _ cont (fuel-9) (by omega) emptyBounds emptyOK ok
  have pword := boundWords valid
  unfold MatrixRows.frame at atEnd
  dsimp only [cont] at atEnd
  rw [show Matrix.checkColumn aid gid ++ Matrix.nextCol ++ Matrix.columnLoop aid pid gid :: tail =
    Matrix.checkColumn aid gid ++ (Matrix.nextCol ++ Matrix.columnLoop aid pid gid :: tail) by rfl] at atEnd
  cases flag : t.wide with
  | false =>
    rw [flag, show f=f-13+13 by omega] at atEnd
    obtain ⟨checked,after,live⟩ := MatrixColumn.short_accepts p aid gid (f-13) c t.a t.b m (rows m) ts
      (Addition.normalized t.pos) (Addition.normalized t.neg) _ atEnd
    obtain ⟨pos,neg⟩ := stays flag
    have validColumn : MatrixColumn.valid c (MatrixFold.posTotal t) (MatrixFold.negTotal t) := by
      simpa only [MatrixFold.posTotal,MatrixFold.negTotal,pos,neg,Nat.zero_add] using checked
    rw [show f-13+1 = (f-15)+3 by omega, MatrixLoops.advance_column p _ j] at live
    exact ⟨MatrixFold.check_column _ _ _ history validColumn,
      ⟨_,_,by unfold allowance;omega,by omega,live⟩⟩
  | true =>
    rw [flag,show f=f-200+200 by omega] at atEnd
    obtain ⟨checked,rest,pos,neg,after,lower,smaller,live⟩ := MatrixColumn.wide_accepts p aid gid c (f-200) t.a t.b
      adder cmp t.pos t.neg pword.1 pword.2 m (rows m) ts _ atEnd
    rw [show rest=rest-3+3 by omega,MatrixLoops.advance_column p _ j] at live
    exact ⟨MatrixFold.check_column _ _ _ history checked,
      ⟨_,_,by unfold allowance;omega,by omega,live⟩⟩

theorem columns_valid (p : Nat → Option Fn) (aid pid gid : Nat)
    (fn : p pid=some (Product.compiled aid)) (adder : p aid=some Addition.compiled)
    (cmp : p gid=some Comparison.compiled) (m : Input) (c n fuel : Nat) (left : c+n=columns m)
    (enough : n*allowance m + 4 ≤ fuel) (s : Scratch)
    (ok : Matrix.result p fuel (MatrixLoops.outer m c s)
      [Matrix.columnLoop aid pid gid,.ret (.const (.flag true))] = some (.flag true)) :
    ∀ k, c ≤ k → k < columns m → MatrixColumn.valid k (subtotal false (full m) k) (subtotal true (full m) k) := by
  induction n generalizing c fuel s with
  | zero => intro k lo hi; omega
  | succ n ih =>
    rw [Nat.add_mul,Nat.one_mul] at enough
    let j : MatrixLoops.Column m := ⟨c,by omega⟩
    obtain ⟨now,rest,after,budget,steps,live⟩ := column p aid pid gid fn adder cmp j fuel (by omega) s _ ok
    intro k lower high
    by_cases eq : k=c
    · subst k; exact now
    · exact ih (c+1) rest (by omega) (by omega) after live k (by omega) high

theorem sound_with_budget (p : Nat → Option Fn) (id aid pid gid : Nat)
    (entry : p id=some (Matrix.compiled aid pid gid))
    (adder : p aid=some Addition.compiled) (product : p pid=some (Product.compiled aid))
    (cmp : p gid=some Comparison.compiled) (m : Input) (xs : List Int) (width : xs.length+1=columns m)
    (fuel : Nat) (budget : columns m * allowance m + 23 ≤ fuel)
    (ok : observe p fuel id [.words (cells m),.words (multipliers m),.word (columns m)] none =
      some (.flag true,none)) :
    ¬ (∀ r ∈ decoded (full m), 0 ≤ value r.2 xs) := by
  rw [MatrixEntry.count p id aid pid gid fuel entry] at ok
  obtain ⟨v,live,returned⟩ := Option.map_eq_some_iff.mp ok
  have value : v = .flag true := congrArg Prod.fst returned
  rw [value] at live
  rw [show fuel=fuel-19+19 by omega, MatrixEntry.accepted_input p _ m, MatrixLoops.initial_frame] at live
  have all := columns_valid p aid pid gid product adder cmp m 0 (columns m) (fuel-19) (by omega) (by omega) _ live
  apply MatrixWire.from_columns _ _ width
  · exact all 0 (by omega) m.colsPositive
  · intro c hc small
    simpa only [MatrixColumn.valid,if_neg (Nat.ne_of_gt hc)] using all c (by omega) small

/-- Acceptance of the actual matrix driver at any fuel implies a genuine
integer contradiction, including when the supplied fuel is smaller than
the budget used to decompose the loop proof. -/
theorem sound (p : Nat → Option Fn) (id aid pid gid : Nat)
    (entry : p id=some (Matrix.compiled aid pid gid))
    (adder : p aid=some Addition.compiled) (product : p pid=some (Product.compiled aid))
    (cmp : p gid=some Comparison.compiled) (m : Input) (xs : List Int) (width : xs.length+1=columns m)
    (fuel : Nat) (ok : observe p fuel id [.words (cells m),.words (multipliers m),.word (columns m)] none =
      some (.flag true,none)) : ¬ (∀ r ∈ decoded (full m), 0 ≤ value r.2 xs) := by
  let budget := columns m*allowance m+23
  exact sound_with_budget p id aid pid gid entry adder product cmp m xs width (fuel+budget)
    (by dsimp [budget]; omega) (extend_observe p fuel budget id _ _ _ ok)


/-- Interpret a raw native acceptance against the original signed rows. The
two data equalities specify the actual call shape, including zero-row
omission and the exact supplied multiplier for each retained row. -/
theorem signed (p : Nat → Option Fn) (id aid pid gid : Nat)
    (entry : p id=some (Matrix.compiled aid pid gid))
    (adder : p aid=some Addition.compiled) (product : p pid=some (Product.compiled aid))
    (cmp : p gid=some Comparison.compiled) (m : Input) (rs : WeightedRows)
    (ws : multipliers m=(MatrixTransport.picked rs).map Prod.fst)
    (words : cells m=MatrixTransport.flatten (columns m) (MatrixTransport.picked rs))
    (xs : List Int) (width : xs.length+1=columns m)
    (fuel : Nat) (ok : observe p fuel id [.words (cells m),.words (multipliers m),.word (columns m)] none =
      some (.flag true,none)) : ¬ (∀ r ∈ rs, 0 ≤ value r.2 xs) := by
  intro allRows
  exact sound p id aid pid gid entry adder product cmp m xs width fuel ok
    (MatrixTransport.reflects m rs ws words xs width allRows)

/-- Each reference counterexample branch is submitted as ordinary flattened
signed rows to the actual extracted matrix program, with arbitrary witnesses. -/
theorem formula (p : Nat → Option Fn) (id aid pid gid : Nat)
    (entry : p id=some (Matrix.compiled aid pid gid)) (adder : p aid=some Addition.compiled)
    (product : p pid=some (Product.compiled aid)) (cmp : p gid=some Comparison.compiled)
    (premise claim : Formula) (n : Nat)
    (certificates : ∀ b ∈ (Formula.both premise (.neg claim)).branches true,
      ∃ (m : Input) (weights : List Nat) (fuel : Nat), columns m=n+1 ∧
        multipliers m=(MatrixTransport.picked (weights.zip b)).map Prod.fst ∧
        cells m=MatrixTransport.flatten (columns m) (MatrixTransport.picked (weights.zip b)) ∧
        observe p fuel id [.words (cells m),.words (multipliers m),.word (columns m)] none=some (.flag true,none))
    (xs : List Int) (width : xs.length=n) (assumed : premise.truth xs=true) :
    claim.truth xs=true := by
  cases verdict : claim.truth xs with
  | true => rfl
  | false =>
    have covered := covers (.both premise (.neg claim)) xs
    simp only [Formula.truth,assumed,verdict,Bool.not_false,Bool.true_and] at covered
    obtain ⟨b,hb,satisfied⟩ := covered
    obtain ⟨m,w,f,cols,ws,bytes,accepted⟩ := certificates b hb
    apply False.elim
    apply signed p id aid pid gid entry adder product cmp m (w.zip b) ws bytes xs (by omega) f accepted
    intro r member
    exact satisfied r.2 (List.of_mem_zip member).2

end NativeProof.MatrixDriver
