import audit.NativeProof.MixedReceipt

/-! Sufficient conditions for the small-word path of the actual evaluator.
No result is inferred for other paths. -/
namespace NativeProof.ShortReplay
open CoreExec MatrixWire
open Comparison (Scratch)
open MatrixLoops (zeros)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

def increment (m : Input) (r c : Nat) := field m r c 1 * weight m r
def nextA (m : Input) (r c a : Nat) :=
  if field m r c 0 = 0 then a + increment m r c else a
def nextB (m : Input) (r c b : Nat) :=
  if field m r c 0 = 1 then b + increment m r c else b

def small (m : Input) (r c a b : Nat) : Bool :=
  decide (weight m r ≠ 0 ∧ field m r c 0 ≤ 1 ∧
    MatrixClassify.eligible (field m r c 1) (field m r c 2) (weight m r) = true ∧
    a + increment m r c < 2^64 ∧ b + increment m r c < 2^64)

/-- Positive and negative cases take checked word arithmetic. All state writes
are threaded through the continuation, which must work for arbitrary scratch. -/
private theorem add (p : Nat → Option Fn) (fuel : Nat) (m : Input) (r c a b : Nat)
    (st : Scratch) (tail : List Stmt) (ok : small m r c a b = true)
    (next : ∀ t, Matrix.result p fuel
      (MatrixRead.frame m r c zeros zeros (nextA m r c a) (nextB m r c b) false t)
      tail = some (.flag true)) :
    Matrix.result p (fuel+12)
      (MatrixClassify.frame m r c zeros zeros a b false (weight m r) (field m r c 0)
        (field m r c 1) (field m r c 2) st)
      (Matrix.shortRow ++ tail) = some (.flag true) := by
  obtain ⟨nz,sign,_,afit,bfit⟩ := of_decide_eq_true ok
  have prod : increment m r c < 2^64 := by omega
  rcases (show field m r c 0 = 0 ∨ field m r c 0 = 1 by omega) with h | h
  · let u : MatrixAccumulate.Small := ⟨a,field m r c 1,weight m r,prod,afit,nz⟩
    rw [h]
    have step := MatrixAccumulate.short_positive p u fuel m r c zeros zeros b false (field m r c 2) st tail
    simp only [nextA,nextB,h,↓reduceIte,Nat.zero_ne_one] at next
    exact step.trans (next _)
  · let u : MatrixAccumulate.Small := ⟨b,field m r c 1,weight m r,prod,bfit,nz⟩
    rw [h]
    have step := MatrixAccumulate.short_negative p u fuel m r c zeros zeros a false (field m r c 2) st tail
    simp only [nextA,nextB,h,↓reduceIte,Nat.one_ne_zero] at next
    exact step.trans (next _)

private theorem one (p : Nat → Option Fn) (pid fuel : Nat) {m : Input} (z : Cursor m)
    (a b : Nat) (st : Scratch) (tail : List Stmt)
    (ok : small m (MatrixRead.row z) (MatrixRead.col z) a b = true)
    (next : ∀ f, fuel ≤ f → ∀ t, Matrix.result p f
      (MatrixRead.frame m (MatrixRead.row z+1) (MatrixRead.col z) zeros zeros
        (nextA m (MatrixRead.row z) (MatrixRead.col z) a)
        (nextB m (MatrixRead.row z) (MatrixRead.col z) b) false t)
      (Matrix.rowLoop pid :: tail) = some (.flag true)) :
    Matrix.result p (fuel+43) (MatrixRead.frame m (MatrixRead.row z) (MatrixRead.col z)
      zeros zeros a b false st) (Matrix.rowLoop pid :: tail) = some (.flag true) := by
  let r := MatrixRead.row z
  let c := MatrixRead.col z
  obtain ⟨nz,sign,short,_,_⟩ := of_decide_eq_true ok
  have nonzero : (Val.word (weight m (MatrixRead.row z)) != Val.word 0) = true := by
    simpa [bne] using nz
  have valid : MatrixRead.badSign (field m (MatrixRead.row z) (MatrixRead.col z) 0) = false := by
    simpa [MatrixRead.badSign] using sign
  rw [MatrixRead.read_weight p pid (fuel+37),nonzero,MatrixRead.read_fields p pid (fuel+24) z]
  rw [valid,show Matrix.checkSign ++ Matrix.classify ++ Matrix.addRow pid ++
          (Matrix.nextRow ++ Matrix.rowLoop pid :: tail) =
        Matrix.checkSign ++ (Matrix.classify ++ Matrix.addRow pid ++
          (Matrix.nextRow ++ Matrix.rowLoop pid :: tail)) by rfl,
        MatrixRead.check_sign p (fuel+22)]
  simp only [Bool.false_eq_true,↓reduceIte]
  rw [MatrixClassify.rebind z]
  let s := MatrixRead.fieldsState m r c (MatrixRead.weightState m r st true) false
  let rest := Matrix.nextRow ++ Matrix.rowLoop pid :: tail
  obtain ⟨spent,t,limit,go⟩ := MatrixClassify.classify p m r c zeros zeros a b false
    (weight m r) (field m r c 0) (field m r c 1) (field m r c 2) (fuel+16) s
    (Matrix.addRow pid ++ rest)
  rw [show Matrix.classify ++ Matrix.addRow pid ++
          (Matrix.nextRow ++ Matrix.rowLoop pid :: tail) =
        Matrix.classify ++ (Matrix.addRow pid ++ rest) by rfl,go]
  change MatrixClassify.eligible (field m r c 1) (field m r c 2) (weight m r) = true at short
  rw [short,show fuel+16+7-spent = fuel+(7-spent)+15+1 by omega,
    MatrixAccumulate.dispatch p pid (fuel+(7-spent)+15)]
  apply add p (fuel+(7-spent)+3) m r c a b _ rest ok
  intro u
  unfold rest r c
  rw [MatrixLoops.advance_row p _ z]
  exact next _ (by omega) _

def test (c a b : Nat) := if c=0 then decide (a<b) else decide (a=b)

def scan (m : Input) (c : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0, _, a, b => test c a b
  | n+1, r, a, b => small m r c a b &&
      scan m c n (r+1) (nextA m r c a) (nextB m r c b)

/-- The fuel bound includes the three instructions leaving the row loop. -/
private theorem scan_sound (p : Nat → Option Fn) (pid : Nat) (m : Input) (c : Nat)
    (hc : c < columns m) (tail : List Stmt)
    (n r a b fuel extra : Nat) (st : Scratch) (left : r+n = rows m)
    (enough : extra + 43*n + 3 ≤ fuel) (ok : scan m c n r a b = true)
    (next : ∀ f, extra ≤ f → ∀ x y, test c x y = true → ∀ t,
      Matrix.result p f (MatrixRead.frame m (rows m) c zeros zeros x y false t) tail =
        some (.flag true)) :
    Matrix.result p fuel (MatrixRead.frame m r c zeros zeros a b false st)
      (Matrix.rowLoop pid :: tail) = some (.flag true) := by
  induction n generalizing r a b fuel st with
  | zero =>
    rw [Nat.add_zero] at left
    subst r
    rw [show fuel=fuel-3+3 by omega,MatrixLoops.rows_done]
    exact next _ (by omega) a b ok _
  | succ n ih =>
    simp only [scan,Bool.and_eq_true] at ok
    let z : Cursor m := ⟨r,c,by omega,hc⟩
    rw [show fuel=fuel-43+43 by omega]
    apply one p pid (fuel-43) z a b st tail ok.1
    intro f le t
    exact ih (r+1) _ _ f t (by omega) (by omega) ok.2

/-- The checker writes only scratch slots while testing this column.
Restating the writes permits a frame equality without referring to private
declarations from the original short-column proof. -/
private def passed (s : Scratch) (first : Bool) : Scratch :=
  if first then ProductLoop.writes s [(71,.flag true),(72,.flag true),(74,.flag false),(73,.flag false),
    (76,.flag false),(77,.flag false),(75,.flag false)]
  else ProductLoop.writes s [(71,.flag true),(72,.flag false),(73,.flag false),
    (76,.flag true),(78,.flag false),(77,.flag false),(75,.flag false)]

private theorem frame (m : Input) (r : Nat) (s : Scratch) (first : Bool) (c a b : Nat) :
    Matrix.frame c zeros zeros a b false (passed (MatrixRead.inputs m r s) first) =
      MatrixRead.frame m r c zeros zeros a b false (passed s first) := by
  cases first <;> rfl

private theorem finish (p : Nat → Option Fn) (aid gid fuel c a b : Nat)
    (m : Input) (s : Scratch) (tail : List Stmt) (ok : test c a b = true)
    (next : ∀ t, Matrix.result p (fuel+1)
      (MatrixRead.frame m (rows m) c zeros zeros a b false t) tail = some (.flag true)) :
    Matrix.result p (fuel+13) (MatrixRead.frame m (rows m) c zeros zeros a b false s)
      (Matrix.checkColumn aid gid ++ tail) = some (.flag true) := by
  unfold MatrixRead.frame
  unfold test at ok
  rw [MatrixColumn.short_column,if_pos ok]
  change Matrix.result p (fuel+1) (Matrix.frame c zeros zeros a b false
    (passed (MatrixRead.inputs m (rows m) s) (c == 0))) tail = _
  rw [frame]
  exact next _

def check (m : Input) : Nat → Nat → Bool
  | 0, _ => true
  | n+1, c => scan m c (rows m) 0 0 0 && check m n (c+1)

def cost (m : Input) := 43 * rows m + 27

private theorem all (p : Nat → Option Fn) (aid pid gid : Nat) (m : Input)
    (n c fuel : Nat) (st : Scratch) (left : c+n=columns m)
    (enough : n*cost m+4 ≤ fuel) (ok : check m n c = true) :
    Matrix.result p fuel (MatrixLoops.outer m c st)
      [Matrix.columnLoop aid pid gid,.ret (.const (.flag true))] = some (.flag true) := by
  induction n generalizing c fuel st with
  | zero =>
    rw [Nat.add_zero] at left
    subst c
    rw [show fuel=fuel-4+4 by omega,MatrixLoops.column_end]
  | succ n ih =>
    simp only [check,Bool.and_eq_true] at ok
    let col : MatrixLoops.Column m := ⟨c,by omega⟩
    have bound : n*cost m + 4 + 27 + 43*rows m ≤ fuel := by
      rw [Nat.succ_mul] at enough
      unfold cost at *
      omega
    erw [show fuel=fuel-9+9 by omega,MatrixLoops.column_begin p _ _ _ _ col]
    apply scan_sound p pid m c (by omega) _ _ _ _ _ _ (n*cost m+4+15) _
      (Nat.zero_add _) (by omega) ok.1
    intro f ge a b test' s
    rw [show f=f-13+13 by omega, List.append_assoc]
    apply finish p aid gid _ c a b m s _ test'
    intro t
    erw [show f-13+1 = f-15+3 by omega,MatrixLoops.advance_column p _ col]
    exact ih (c+1) _ _ (by omega) (by omega) ok.2

/-- A positive result constructs the concrete successful execution of the
original embedded program. In particular this is stronger than checking the
weighted arithmetic in isolation. -/
theorem observes (k : DirectAffineGoal.Kernel) (fuel : Nat) (m : Input)
    (enough : columns m * cost m + 27 ≤ fuel)
    (ok : check m (columns m) 0 = true) :
    observe k.program fuel k.entryId [.words (cells m),.words (multipliers m),.word (columns m)] none =
      some (.flag true,none) := by
  rw [MatrixEntry.count _ _ _ _ _ _ k.entry,show fuel=fuel-23+23 by omega,
      MatrixEntry.accepted_input,MatrixLoops.initial_frame,
      all k.program k.addId k.productId k.compareId m _ _ _ _ (Nat.zero_add _) (by omega) ok]
  rfl

open EvidenceReplay

/-- Check shape and all 64-bit conversions on the exact two vectors returned
by the host, before applying the sufficient condition above. -/
def quick (fuel : Nat) (matrix : Matrix) (ws : Weights) : Bool :=
  match HostMatrixSource.build matrix ws with
  | .invoke data weights cols =>
    if h : 0 < weights.length ∧ 0 < cols ∧ weights.length*cols ≤ 65536 ∧
        data.length = 3 * (weights.length*cols) ∧
        data.all (fun x => x < 2^64) = true ∧ weights.all (fun x => x < 2^64) = true then
      let m : Input := ⟨data,weights,cols,h.1,h.2.1,h.2.2.1,h.2.2.2.1,
        fun x hx => of_decide_eq_true (List.all_eq_true.mp h.2.2.2.2.1 x hx),
        fun x hx => of_decide_eq_true (List.all_eq_true.mp h.2.2.2.2.2 x hx)⟩
      decide (columns m * cost m + 27 ≤ fuel) && check m (columns m) 0
    else false
  | _ => false

theorem successful (k : DirectAffineGoal.Kernel) (f : Nat) (matrix : Matrix)
    (ws : Weights) (ok : quick f matrix ws = true) : MixedReceipt.invoke k f matrix ws = true := by
  unfold quick at ok
  unfold MixedReceipt.invoke
  cases built : HostMatrixSource.build matrix ws with
  | reject | limit => simp [built] at ok
  | invoke data weights cols =>
    rw [built] at ok
    dsimp only at ok
    split at ok
    · obtain ⟨enough,passed⟩ := Bool.and_eq_true_iff.mp ok
      exact decide_eq_true (observes k f _ (of_decide_eq_true enough) passed)
    · contradiction

/-- Every certified short execution is an execution of the original checker.
All pre-checks, exact identities, canonical bytes and branch order are shared. -/
theorem sufficient {G : Type} {read : Bytes → Option Cert} {encode : Cert → Option Bytes}
    {route : Regenerate G} {k : DirectAffineGoal.Kernel} {f : Nat} {e : Expected}
    {g : G} {bytes : Bytes}
    (ok : accept read encode route (quick f) e g bytes = some ()) :
    accept read encode route (MixedReceipt.invoke k f) e g bytes = some () := by
  unfold accept at *
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at ok ⊢
  obtain ⟨u,limit,c,decoded,v,identity,b,encoded,x,same,ms,regen,y,count,all⟩ := ok
  refine ⟨u,limit,c,decoded,v,identity,b,encoded,x,same,ms,regen,y,count,?_⟩
  have checked : (ms.zip c.weights).all (fun (m,w) => quick f m w) = true := by
    simpa [guard] using all
  apply if_pos
  apply List.all_eq_true.mpr
  intro pair mem
  exact successful k f pair.1 pair.2 (List.all_eq_true.mp checked pair mem)

#print axioms observes
#print axioms sufficient

end NativeProof.ShortReplay
