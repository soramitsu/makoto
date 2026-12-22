import RemainingSupport
namespace NiuePay.RemainingComputed
open ExecutionOperands ExecutionWrites RemainingSupport
open OperandMachine OperandCorpus OperandPlan RemainingEffect
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
noncomputable section

def widthFrom (i : Nat) :=
  if i == 0 then 8 else if i == 1 then 8 else if i == 2 then 16 else if i == 3 then 32 else 64

def hi : Field := ⟨22,2,by decide,by decide⟩
def mid : Field := ⟨19,2,by decide,by decide⟩
def lo : Field := ⟨16,3,by decide,by decide⟩

def displacement (word i : Nat) : Int :=
  ((2 * widthFrom i : Nat) : Int) -
    ((slice hi word ++ slice mid word ++ slice lo word).toNat : Int)

theorem shape (x : Scalar.Inputs) :
    (Scalar.Corpus.shape21.run x (by trivial)).src =
    .number (displacement x.word (x.active "esize" 4).val) := by rfl

def chosen (f : Frame) := ((observe f false t3).map Prod.fst).getD 0 % 5
def angle (f : Frame) := displacement f.word (chosen f)

theorem angle_eq (f : Frame) : angle f = angle (rep (rotWord (rotKey f.word))) := by
  have h := rot_same f
  have a := BitVec.eq_of_toNat_eq (h hi (by decide))
  have b := BitVec.eq_of_toNat_eq (h mid (by decide))
  have c := BitVec.eq_of_toNat_eq (h lo (by decide))
  unfold angle displacement chosen
  rw [a,b,c,trace_eq h t3 rfl rfl (by decide +kernel)]

/-- Cover even the default selector at an all-zero size field. The
decoder may throw before it uses the value, but its bound remains true. -/
theorem angles :
    (List.range 128).all (fun i => decide (0 < angle (rep (rotWord i)))) = true :=
  by decide +kernel

theorem positive (f : Frame) : 0 < angle f := by
  have lt : rotKey f.word < 128 := by unfold rotKey segKey; omega
  rw [angle_eq]
  exact of_decide_eq_true (List.all_eq_true.mp angles _ (List.mem_range.mpr lt))

def literal (n : Nat) (h : n < 2^63) : Formula := .base (.constant n h) rfl

def dup (vl : Nat) (h : vl < 2^63) : Program :=
  ([],[literal vl h,u1,u100,u101,u4])

def xar (vl w : Nat) (h : vl < 2^63) (g : w < 2^63) : Program :=
  ([p1],[literal vl h,u1,literal w g,u4,u217])

def correct (mode : Mode) (p : Program) :=
  ∀ (r : Registers) (a : Args) (h : admissible (context OperandEntry.sail false r) p),
    invoke (context OperandEntry.sail false r) p h false = some a → valid a mode

def combined (f : Frame) (vl : Nat) : Option Args := do
  let rest ← (do
    let rest ← (do
      let x ← (observe f false t7).map Prod.snd
      let rest ← (do
        let y ← (observe f false t8).map Prod.snd
        return [y,source f.word () Fixed.a4])
      return x :: rest)
    return source f.word () Fixed.a1 :: rest)
  return .number vl :: rest

theorem duplicate (vl : Nat) (small : vl < 2^63) (len : vl ∈ InnerEffects.lengths) :
    correct .duplicateQ (dup vl small) := by
  intro r args h out
  let f := (context OperandEntry.sail false r).frame
  change combined f vl = some args at out
  obtain ⟨i,j,x,y,first,second,width,index⟩ := segment f
  simp [combined,first,second] at out
  subst args
  exact ⟨len,width,index⟩

theorem rotate (vl w : Nat) (small : vl < 2^63) (bound : w < 2^63)
    (len : vl ∈ InnerEffects.lengths) (sz : w ∈ InnerEffects.sizes) :
    correct .rotate (xar vl w small bound) := by
  intro r args h out
  let f := (context OperandEntry.sail false r).frame
  have expected : invoke (context OperandEntry.sail false r) (xar vl w small bound) h false =
      some [.number vl,source r.word.toNat () Fixed.a1,.number w,source r.word.toNat () Fixed.a4,
        .number (angle f)] := by rfl
  have eq := Option.some.inj (out.symm.trans expected)
  subst args
  exact ⟨len,sz,Int.le_of_lt (positive f)⟩

#print axioms shape
#print axioms angle_eq
#print axioms angles
#print axioms positive
#print axioms duplicate
#print axioms rotate
end
end NiuePay.RemainingComputed
