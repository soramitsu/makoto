import IntegratedStage

/-! Instantiate the stage invariant on the prologue's admitted input and
    the pinned zero pre/post-size choices. -/
namespace NiuePay.IntegratedStart
open IntegratedMemory IntegratedCursor IntegratedStage
set_option autoImplicit false
set_option maxHeartbeats 8000000

def plan (i : Input) : Plan := ⟨i.kind,(prepare i).mode⟩
def extent (i : Input) := (limit i).toNat
def rounds (i : Input) := extent i / stride (plan i)
def start (i : Input) : Span := ⟨i.dst,i.src,0⟩
def boundary (i : Input) : Span := ⟨i.dst,i.src,extent i⟩
def issued (i : Input) (rem : Addr) : Head :=
  let a := prepare i
  ⟨a.dst,a.src,a.total,rem⟩

theorem total_size (i : Input) (ok : Valid i) :
    rounds i * stride (plan i) = extent i := by
  have h : extent i % stride (plan i) = 0 := by
    unfold stride
    split
    · rename_i a
      exact (ok (of_decide_eq_true a)).1
    · exact Nat.mod_one _
  have a := Nat.mod_add_div (extent i) (stride (plan i))
  rw [h,Nat.zero_add,Nat.mul_comm] at a
  exact a

theorem reverse (i : Input) : backwards (plan i) = true → (plan i).kind = .cpy := by
  simp only [plan,backwards,Bool.or_eq_true,decide_eq_true_eq]
  exact direction i

theorem good (i : Input) (ok : Valid i) : Good (plan i) (start i) (rounds i) := by
  refine ⟨reverse i,?_,?_⟩
  · simpa only [size,start,total_size i ok,Nat.zero_add] using
      (show extent i < 2^63 from bounded i)
  · intro g
    refine ⟨rfl,?_⟩
    intro pos
    apply (ok g).2
    intro z
    simp [rounds,extent,z] at pos

theorem boundaryGood (i : Input) (ok : Valid i) : Good (plan i) (boundary i) 0 := by
  refine ⟨reverse i,?_,fun h => ⟨(ok h).1,by omega⟩⟩
  simpa [size,boundary,extent] using bounded i

theorem mainHead (i : Input) (ok : Valid i) :
    encode (plan i) (start i) (rounds i) = issued i (prepare i).total := by
  simp only [encode,size,total_size i ok,start,Nat.zero_add,extent,word,BitVec.ofNat_toNat,
             BitVec.setWidth_eq]
  simp only [plan,issued,prepare]
  split <;> split <;> simp

theorem prologueHead (i : Input) :
    encode (plan i) (boundary i) 0 = issued i 0 := by
  simp only [encode,size,boundary,Nat.zero_mul,Nat.add_zero,extent,word,BitVec.ofNat_toNat,
             BitVec.setWidth_eq,plan,issued,prepare]
  split <;> split <;> simp

theorem prologue (i : Input) (data : Byte) (flags : Tag) (fuel : Nat) :
    let h := issued i 0
    wordRun (plan i) ⟨true,data,flags⟩ fuel h =
      some (save (plan i) h ++ [.flags flags],h) := by
  simp only [← prologueHead]
  cases fuel <;> simp [wordRun,done,finish]

theorem mainStage (i : Input) (ok : Valid i) (data : Byte) (flags : Tag) (fuel : Nat) :
    wordRun (plan i) ⟨false,data,flags⟩ fuel (issued i (prepare i).total) =
      if rounds i ≤ fuel then some (logical (plan i) ⟨false,data,flags⟩ (rounds i) (start i))
      else none := by
  rw [← mainHead i ok,lengthExact _ _ _ _ _ (good i ok)]

theorem exhausted (i : Input) (data : Byte) (flags : Tag) :
    let h := (logical (plan i) ⟨false,data,flags⟩ (rounds i) (start i)).2
    h.remaining = 0 ∧ h.total = 0 := by
  have z : word 0 = 0 := rfl
  simpa [start,z] using residual (plan i) ⟨false,data,flags⟩ (start i) (rounds i)

theorem epilogue (p : Plan) (h : Head) (endStage : h.remaining = 0)
    (data : Byte) (flags : Tag) (fuel : Nat) :
    wordRun p ⟨false,data,flags⟩ fuel h = some ([],h) := by
  cases fuel <;> simp [wordRun,endStage,live,finish]

#print axioms total_size
#print axioms reverse
#print axioms good
#print axioms boundaryGood
#print axioms mainHead
#print axioms prologueHead
#print axioms prologue
#print axioms mainStage
#print axioms exhausted
#print axioms epilogue
end NiuePay.IntegratedStart
