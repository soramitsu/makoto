import RegisterBodyObserved

/-! The results carry the actual read value or explicit ordered write,
including the discarded-write case. The same register file is supplied to
both sides, with the scalar and vector fields in the retail numbering. -/
namespace NiuePay.RegisterBody
open RetailDecode
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

def model (c : Bool) := if c then Observed.generated else Observed.sail

/-- Evaluate every explicit case and the default register. -/
theorem dispatch (c : Bool) (n : Nat) (h : n < 31) :
    select n (model c).read = some n ∧ select n (model c).write = some n := by
  have rows : (List.range 31).all (fun i => decide (
      select i (model c).read = some i ∧ select i (model c).write = some i)) = true := by
    cases c <;> decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp rows n (List.mem_range.mpr h))

private theorem trunc (v w : Nat) : cut v w = v % 2^w := by
  simp only [cut,mask,Nat.one_shiftLeft,Nat.and_two_pow_sub_one_eq_mod]

private theorem low (x w m : Nat) (pos : 0 < w) (bound : w ≤ m) :
    slice (word m x) (w-1) 0 = some (word w x) := by
  have a : w-1 < m := by omega
  have b : w-1+1 = w := by omega
  simp [slice,word,a,b,Nat.mod_mod_of_dvd x (Nat.pow_dvd_pow 2 bound)]

def Narrow (w : Nat) := w = 32 ∨ w = 64
def Scalar (w : Nat) := w = 8 ∨ w = 16 ∨ Narrow w
def Vector (w : Nat) := Scalar w ∨ w = 128

private def indexOK : Test := .both (.le (.lit 0) .n) (.le .n (.lit 31))
private def widthOK : Test := .either (.eq .width (.lit 32)) (.eq .width (.lit 64))
private def scalarOK : Test :=
  .either (.eq .width (.lit 8)) (.either (.eq .width (.lit 16)) widthOK)
private def vectorOK : Test :=
  .either (.eq .width (.lit 8)) (.either (.eq .width (.lit 16)) (.either (.eq .width (.lit 32))
    (.either (.eq .width (.lit 64)) (.eq .width (.lit 128)))))
private def notZR : Test := .ne .n (.lit 31)
private def top : Index := .sub .width (.lit 1)

private theorem indexPass (a : Args) (h : a.n ≤ 31) : indexOK.eval a = true := by
  simp [indexOK,Test.eval,Index.eval,h]

private theorem scalarPass (a : Args) (h : Scalar a.width) : scalarOK.eval a = true := by
  simpa [scalarOK,widthOK,Test.eval,Index.eval,Scalar,Narrow] using h

private theorem vectorPass (a : Args) (h : Vector a.width) : vectorOK.eval a = true := by
  simpa [vectorOK,Test.eval,Index.eval,Vector,Scalar,Narrow,or_assoc] using h

private theorem widthPass (a : Args) (h : Narrow a.width) : widthOK.eval a = true := by
  simpa [widthOK,Test.eval,Index.eval,Narrow] using h

private def compact (c : Bool) (b : Bits) : Bits := if c then .small b else b

/-- The normal source and C reads are successful for every valid width.
The zero-register arm does not consult a backing storage slot. -/
theorem xRead (c : Bool) (r : Registers) (a : Args) (h : a.n ≤ 31) (hw : Scalar a.width) :
    run (model c) r a Model.xRead =
      some (.result ⟨a.width,cut (xreg r a.n) a.width⟩) := by
  have shape : (model c).xRead = .check indexOK (.check scalarOK (.branch notZR
      (.result (compact c (.slice (if c then .unpack64 (.getR .n) else .getR .n) top (.lit 0))))
      (.result (compact c (.zeros .width))))) := by cases c <;> rfl
  have wd := hw
  unfold Scalar Narrow at wd
  have small : a.width ≤ 64 := by omega
  have pos : 0 < a.width := by omega
  unfold run
  rw [shape]
  simp only [Body.run,indexPass a h,scalarPass a hw,if_true,notZR,Test.eval,Index.eval,top]
  by_cases zr : a.n = 31
  · cases c <;> simp [zr,compact,Bits.eval,Index.eval,guard,small,xreg,trunc]
  · have d := (dispatch c a.n (by omega)).1
    have e := low (r a.n) _ _ pos small
    simp [word] at e
    cases c <;> simp [zr,compact,Bits.eval,Index.eval,d,e,xreg,trunc,guard,small,word]

theorem xSet (c : Bool) (r : Registers) (a : Args) (h : a.n ≤ 31) (hw : Narrow a.width) :
    run (model c) r a Model.xSet =
      some (if a.n = 31 then .skip else .r a.n (a.value % 2^a.width)) := by
  let v : Bits := .extend .value (.lit 64)
  have shape : (model c).xSet = .check indexOK (.check widthOK (.branch notZR
      (.setR .n (if c then .fixed v else v)) .skip)) := by cases c <;> rfl
  have wd := hw
  unfold Narrow at wd
  have bound : a.width ≤ 64 := by omega
  unfold run
  rw [shape]
  simp only [Body.run,indexPass a h,widthPass a hw,if_true,notZR,Test.eval,Index.eval]
  by_cases zr : a.n = 31
  · simp [zr]
  · have d := (dispatch c a.n (by omega)).2
    cases c <;> simp [zr,Bits.eval,Index.eval,d,v,extend,word,bound,guard]

theorem putXEq (c : Bool) (r : Registers) (a : Args) (h : a.n ≤ 31) (hw : Narrow a.width) :
    (run (model c) r a Model.xSet).bind Outcome.writes =
      some (putX a.n (cut a.value a.width)) := by
  rw [xSet c r a h hw]
  have bound : a.value % 2^a.width < 2^64 := by
    refine Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.pow_le_pow_right (by decide) ?_)
    unfold Narrow at hw
    omega
  by_cases zr : a.n = 31 <;> simp [zr,Outcome.writes,putX,trunc,Nat.mod_eq_of_lt bound]

private theorem vectorResult (sub : Subcall) (c : Bool) (r : Registers) (a : Args) (h : a.n ≤ 31) (hw : Vector a.width) :
    (model c).vRead.run (model c) r a sub =
      some (.result ⟨a.width,cut (vec r a.n) a.width⟩) := by
  have shape : (model c).vRead = .check indexOK (.check vectorOK
      (.result (.slice (.getZ .n) top (.lit 0)))) := by cases c <;> rfl
  have b := hw
  unfold Vector Scalar Narrow at b
  rw [shape]
  simp only [Body.run,indexPass a h,vectorPass a hw,if_true,Bits.eval,Index.eval,top,
    bind,Option.bind_some,low _ a.width 2048 (by omega) (by omega),trunc,vec]
  rfl

theorem vRead (c : Bool) (r : Registers) (a : Args) (h : a.n ≤ 31) (hw : Vector a.width) :
    run (model c) r a Model.vRead =
      some (.result ⟨a.width,cut (vec r a.n) a.width⟩) :=
  vectorResult _ c r a h hw

private theorem subcall (c : Bool) (r : Registers) (i w : Nat) (h : i ≤ 31) (hw : Vector w) :
    readV (model c) r i w = some (word w (vec r i)) := by
  unfold readV
  rw [vectorResult _ c r ⟨i,w,0,0,false,128,false⟩ h hw]
  simp [trunc,word]

private def parts : Test := .either (.eq .part (.lit 0)) (.eq .part (.lit 1))
private def constraintOK : Test :=
  .either (.either (.either (.either (.eq .width (.lit 8)) (.eq .width (.lit 16)))
    (.eq .width (.lit 32))) (.eq .width (.lit 64))) (.eq .width (.lit 128))

def Part (p w : Nat) := p = 0 ∧ Scalar w ∨ p = 1 ∧ Narrow w

private theorem upper (x w : Nat) (hw : Narrow w) :
    slice (word 128 x) (w*2-1) w = some ⟨w,field x w w⟩ := by
  unfold Narrow at hw
  have pos : w ≤ w*2-1 := by omega
  have hi : w*2-1 < 128 := by omega
  have span : w*2-1-w+1 = w := by omega
  have bits : 2^w ∣ 2^(128-w) := Nat.pow_dvd_pow 2 (by omega)
  have prod : 2^128 = 2^w * 2^(128-w) := by rw [← Nat.pow_add,show w+(128-w) = 128 by omega]
  simp only [slice,word,pos,hi,and_self,if_true,span,prod,Nat.mod_mul_right_div_self,
    Nat.mod_mod_of_dvd _ bits,field,Nat.shiftRight_eq_div_pow,trunc]

/-- Upper part at width 32 means bits 63..32, not the top quarter of Q. -/
theorem vPart (c : Bool) (r : Registers) (a : Args) (h : a.n ≤ 31)
    (hw : Part a.part a.width) :
    run (model c) r a Model.vPart =
      some (.result ⟨a.width,field (vec r a.n) (a.width * a.part) a.width⟩) := by
  have shape : (model c).vPart = .check indexOK (.check parts (.branch (.eq .part (.lit 0))
      (.check (.lt .width (.lit 128)) (.check (if c then constraintOK else vectorOK)
        (.result (compact c (.getV .n .width)))))
      (.check widthOK (.result (compact c (.slice (.getV .n (.lit 128))
        (.sub (.mul .width (.lit 2)) (.lit 1)) .width)))))) := by cases c <;> rfl
  have hp : parts.eval a = true := by
    simp [parts,Test.eval,Index.eval]
    rcases hw with ⟨p,_⟩|⟨p,_⟩ <;> simp [p]
  unfold run
  rw [shape]
  simp only [Body.run,indexPass a h,hp,if_true]
  rcases hw with ⟨p,w⟩|⟨p,w⟩
  · have wd := w
    unfold Scalar Narrow at wd
    have le : a.width ≤ 64 := by omega
    have lt : a.width < 128 := by omega
    have cn : constraintOK.eval a = true := by
      simp [constraintOK,Test.eval,Index.eval]
      omega
    have read := subcall c r a.n a.width h (.inl w)
    have pass : (if c then constraintOK else vectorOK).eval a = true := by
      split
      · exact cn
      · exact vectorPass a (.inl w)
    rw [pass]
    cases c <;> simp [p,Test.eval,Index.eval,lt,compact,Bits.eval,read,word,guard,le,field,trunc]
  · have read := subcall c r a.n 128 h (.inr rfl)
    have le : a.width ≤ 64 := by unfold Narrow at w; omega
    rw [widthPass a w]
    cases c <;> simp [p,Test.eval,Index.eval,compact,Bits.eval,read,upper _ _ w,guard,le]

def vlen (a : Args) := if a.sve then a.vl else 128
def Supported (a : Args) := 128 ≤ vlen a ∧ vlen a ≤ 2048

/-- Unprojected high bits of the physical Z register survive the update
in the C model. The source can also request clearing through MAX_VL. -/
def high (r : Registers) (a : Args) :=
  (vec r a.n % 2^2048) / 2^vlen a * 2^vlen a

def zValue (c : Bool) (r : Registers) (a : Args) :=
  (if c then high r a else if a.clear then 0 else high r a) + a.value % 2^a.width

private def active : Index := .sve .vl (.lit 128)
private def keep : Body := .setZ .n (.updateLow (.getZ .n)
  (.sub active (.lit 1)) (.lit 0) (.extend .value active))

private theorem preserve (m : Model) (r : Registers) (a : Args)
    (hw : Vector a.width) (hv : Supported a) :
    keep.run m r a (readV m r) = some (.z a.n (high r a + a.value % 2^a.width)) := by
  have h : active.eval a = vlen a := rfl
  unfold Vector Scalar Narrow at hw
  unfold Supported at hv
  have fit : a.width ≤ vlen a := by omega
  have below : vlen a - 1 < 2048 := by omega
  have topEq : vlen a - 1 + 1 = vlen a := by omega
  simp only [keep,Body.run,Bits.eval,h,Index.eval,Option.bind_some,bind]
  simp [extend,updateLow,word,below,fit,topEq,guard,high,vec,-Nat.reducePow]

theorem vSet (c : Bool) (r : Registers) (a : Args) (h : a.n ≤ 31)
    (hw : Vector a.width) (hv : Supported a) :
    run (model c) r a Model.vSet = some (.z a.n (zValue c r a)) := by
  have shape : (model c).vSet = .check indexOK (.check vectorOK
    (if c then keep else .branch .clear (.setZ .n (.extend .value (.lit 2048))) keep)) := by
    cases c <;> rfl
  unfold run
  rw [shape]
  simp only [Body.run,indexPass a h,vectorPass a hw,if_true]
  have bound : a.width ≤ 2048 := by unfold Vector Scalar Narrow at hw; omega
  cases c
  · by_cases clear : a.clear
    · simp [Body.run,Test.eval,clear,Bits.eval,Index.eval,extend,word,guard,bound,zValue]
    · simpa [Body.run,Test.eval,clear,zValue] using preserve (model false) r a hw hv
  · exact preserve (model true) r a hw hv

private theorem low128 (c : Bool) (r : Registers) (a : Args) (hv : Supported a) :
    zValue c r a % 2^128 = (a.value % 2^a.width) % 2^128 := by
  have hi : high r a % 2^128 = 0 :=
    Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.pow_dvd_pow 2 hv.1) (Nat.dvd_mul_left _ _))
  have topBits : (if c then high r a else if a.clear then 0 else high r a) % 2^128 = 0 := by
    split <;> simp [hi] <;> split <;> simp [hi]
  rw [zValue,Nat.add_mod,topBits,Nat.zero_add,Nat.mod_mod]

theorem putVEq (c : Bool) (r : Registers) (a : Args) (h : a.n ≤ 31)
    (hw : Vector a.width) (hv : Supported a) :
    (run (model c) r a Model.vSet).bind Outcome.writes =
      some (putV a.n (cut a.value a.width)) := by
  rw [vSet c r a h hw hv]
  simp only [Option.bind_some,Outcome.writes,low128 c r a hv,putV,trunc]

theorem preservedZ (r : Registers) (a : Args) (h : a.n ≤ 31)
    (hw : Vector a.width) (hv : Supported a) (keepHigh : a.clear = false) :
    run (model false) r a Model.vSet = run (model true) r a Model.vSet := by
  rw [vSet false r a h hw hv,vSet true r a h hw hv]
  simp [zValue,keepHigh]

/-- Full Z equality for both nondeterministic choices would be false. -/
theorem differentZ :
    let a : Args := {n := 0, width := 128, clear := true}
    let r : Registers := fun j => if j = 33 then 2^128 else 0
    run (model false) r a Model.vSet = some (.z 0 0) ∧
    run (model true) r a Model.vSet = some (.z 0 (2^128)) := by
  decide +kernel

/-- A narrow GPR write followed by an X read, via the actual ordered
update function of the retail model. SP is unchanged, even for XZR. -/
theorem readBack (c : Bool) (r : Registers) (a : Args) (h : a.n ≤ 31) (hw : Narrow a.width) :
    let next := fun writes => updated writes r
    let result := do
      let effects ← run (model c) r a Model.xSet
      let writes ← effects.writes
      let x ← run (model c) (next writes) {a with width := 64} Model.xRead
      return (x,next writes 31)
    result = some (.result ⟨64,if a.n = 31 then 0 else a.value % 2^a.width⟩,r 31) := by
  have fit : a.value % 2^a.width < 2^64 := by
    refine Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _))
      (Nat.pow_le_pow_right (by decide) ?_)
    unfold Narrow at hw
    omega
  have rd := fun s => xRead c s {a with width := 64} h (.inr (.inr (.inr rfl)))
  simp only [xSet c r a h hw,bind,Option.bind_some,rd,pure]
  by_cases eq : a.n = 31
  · simp [eq,Outcome.writes,xreg,updated,cut]
  · simp [eq,Outcome.writes,xreg,updated,trunc,List.lookup,beq_eq_false_iff_ne.mpr (Ne.symm eq),Nat.mod_eq_of_lt fit]

/-- A two-limb import has no nonzero vector bits outside the Q view. -/
def Imported (r : Registers) := ∀ i, i ≤ 31 → vec r i < 2^128

theorem fromLimbs (r : Registers) (lo hi : Nat → BitVec 64)
    (packed : ∀ i, i ≤ 31 → vec r i = (lo i).toNat + (hi i).toNat * 2^64) :
    Imported r := by
  intro i h
  rw [packed i h]
  have lowBound := (lo i).isLt
  have highBound := (hi i).isLt
  omega

theorem importedZ (c : Bool) (r : Registers) (a : Args) (h : a.n ≤ 31)
    (hw : Vector a.width) (hv : Supported a) (fit : Imported r) :
    run (model c) r a Model.vSet = some (.z a.n (a.value % 2^a.width)) := by
  have large : 2^128 ≤ 2^vlen a := Nat.pow_le_pow_right (by decide) hv.1
  have small : vec r a.n % 2^2048 < 2^vlen a :=
    Nat.lt_of_le_of_lt (Nat.mod_le _ _) (Nat.lt_of_lt_of_le (fit _ h) large)
  have zero : high r a = 0 := by rw [high,Nat.div_eq_of_lt small,Nat.zero_mul]
  rw [vSet c r a h hw hv]
  simp [zValue,zero]

/-- Full physical update, with no implicit projection/truncation. -/
def write (r : Registers) : Outcome → Option Registers
  | .result _ => none
  | .skip => some r
  | .r i v => some (fun j => if j = i then v else r j)
  | .z i v => some (fun j => if j = 33+i then v else r j)

structure Request where
  simd : Bool
  args : Args
  bound : args.n ≤ 31
  valid : if simd then Vector args.width ∧ Supported args else Narrow args.width

def commit (c : Bool) (r : Registers) (q : Request) :=
  (run (model c) r q.args (if q.simd then Model.vSet else Model.xSet)).bind (write r)

theorem stable (r : Registers) (fit : Imported r) (q : Request) :
    ∃ s, Imported s ∧ ∀ c, commit c r q = some s := by
  rcases q with ⟨simd,a,h,valid⟩
  cases simd
  · change Narrow a.width at valid
    by_cases zr : a.n = 31
    · exact ⟨r,fit,fun c => by simp [commit,xSet c r a h valid,zr,write]⟩
    · refine ⟨fun j => if j = a.n then a.value % 2^a.width else r j,?_,?_⟩
      · intro i hi
        have ne : 33+i ≠ a.n := by omega
        simpa [vec,ne] using fit i hi
      · intro c
        simp [commit,xSet c r a h valid,zr,write]
  · change Vector a.width ∧ Supported a at valid
    refine ⟨fun j => if j = 33+a.n then a.value % 2^a.width else r j,?_,?_⟩
    · intro i hi
      simp only [vec]
      split
      · refine Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _))
          (Nat.pow_le_pow_right (by decide) ?_)
        have w := valid.1
        unfold Vector Scalar Narrow at w
        omega
      · exact fit i hi
    · intro c
      simp [commit,importedZ c r a h valid.1 valid.2 fit,write]

/-- No high-Z discrepancy is possible in a sequence consisting of these
two write helpers from narrow inputs. Neither side projects between calls. -/
theorem sequence (qs : List Request) (r : Registers) (fit : Imported r) :
    ∃ s, Imported s ∧ ∀ c, qs.foldlM (commit c) r = some s := by
  induction qs generalizing r with
  | nil => exact ⟨r,fit,fun _ => rfl⟩
  | cons q qs ih =>
    obtain ⟨s,ok,step⟩ := stable r fit q
    obtain ⟨u,ok',rest⟩ := ih s ok
    exact ⟨u,ok',fun c => by simp [List.foldlM_cons,step c,rest c]⟩

#print axioms dispatch
#print axioms xRead
#print axioms xSet
#print axioms putXEq
#print axioms readBack
#print axioms vRead
#print axioms vPart
#print axioms vSet
#print axioms putVEq
#print axioms preservedZ
#print axioms differentZ
#print axioms fromLimbs
#print axioms importedZ
#print axioms stable
#print axioms sequence

end NiuePay.RegisterBody
