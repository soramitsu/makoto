import DynamicRanges
import Instructions

/-! The caller computes its index slots before the call. The array and
the copied source position come from its live frame. The callee receives
only the element or slice selected by these checked slots. -/
namespace Makoto.S1.Loans

def putElement (x : Nat) (s : Frame) : Except Fault Frame :=
  execute ⟨5,0⟩ s (.assign ⟨0,[]⟩ (.const (.num .u8 x)))

def putFirst (x : Nat) (s : Frame) : Except Fault Frame := do
  let t ← execute ⟨5,0⟩ s (.bounds 1 (.const (.num .usize 0)) ⟨0,[]⟩)
  execute ⟨5,1⟩ t (.assign ⟨0,[.index 1]⟩ (.const (.num .u8 x)))

def runLoan (site : Nat) (g : Loan) (put : Frame → Except Fault Frame) (s : Frame) :
    Except Fault Frame := do
  let input ← need ⟨6,site⟩ (snapshot s (fun _ => none) [g])
  let out ← put input
  need ⟨6,site⟩ (restore out [g] s)

def elementStep (site src dst x : Nat) (s : Frame) : Except Fault Frame := do
  let t ← execute ⟨6,site⟩ s (.bounds dst (.copy src) ⟨0,[]⟩)
  runLoan (site+1) (element 0 0 dst) (putElement x) t

def windowStep (site src l h hi x : Nat) (s : Frame) : Except Fault Frame := do
  let t ← execute ⟨6,site⟩ s (.range ⟨0,[]⟩ (.copy src) (.const (.num .usize hi)) l h)
  runLoan (site+1) (projected 0 0 [.range l h]) (putFirst x) t

variable {s t input out : Frame} {xs : List Value} {k src dst x l h hi : Nat}

theorem runLoan_ok {site : Nat} {g : Loan} {put : Frame → Except Fault Frame}
    (saved : snapshot s (fun _ => none) [g] = some input)
    (ran : put input = .ok out) (back : restore out [g] s = some t) :
    runLoan site g put s = .ok t := by
  simp only [runLoan,saved,need,Bind.bind,Except.bind,ran,back]

private theorem byte_fits (small : x < 2^8) : Ty.u8.Fits x := by
  change (0 : Int) ≤ x ∧ (x : Int) ≤ 255
  omega

private theorem size_fits (fits : k < 2^64) : Ty.usize.Fits k := by
  change (0 : Int) ≤ k ∧ (k : Int) ≤ 18446744073709551615
  omega

private theorem uslot (idx : s src = some (.num .usize k)) (fits : k < 2^64) :
    index s src = some k := by
  simp [index,idx,Value.num,guard,size_fits fits]

private theorem constant (s : Frame) {ty : Ty} {v : Int} (ok : ty.Fits v) :
    operand s (.const (.num ty v)) = some (.num ty v,s) := by
  simp [operand,Value.num,Value.literal,ok]

private theorem copied (idx : s src = some (.num .usize k)) :
    operand s (.copy src) = some (.num .usize k,s) := by
  simp [operand,readSlot,idx,Value.num,Value.allowed,guard]

private theorem arrayView (source : s 0 = some (.array xs))
    (live : ∀ v ∈ xs, v.allowed .read = true) :
    readView s ⟨0,[]⟩ = some ⟨.array xs,some⟩ := by
  simp [readView,view,source,descend,Value.allowed,allowed_all_iff.mpr live]

private theorem bounds_ok {o : Operand} (loc : Makoto.S1.Site)
    (source : s 0 = some (.array xs)) (live : ∀ v ∈ xs, v.allowed .read = true)
    (idx : operand s o = some (.num .usize k,s)) (inside : k < xs.length) :
    execute loc s (.bounds dst o ⟨0,[]⟩) =
      .ok (setSlot s dst (some (.num .usize k))) := by
  simp only [execute,idx,Bind.bind,Except.bind,need,Value.num,arrayView source live,Value.elems]
  rw [if_neg (by omega)]
  rfl

private theorem range_ok (loc : Makoto.S1.Site)
    (source : s 0 = some (.array xs)) (live : ∀ v ∈ xs, v.allowed .read = true)
    (idx : s src = some (.num .usize k)) (ord : k < hi) (bound : hi ≤ xs.length)
    (fits : hi < 2^64) (ne : l ≠ h) :
    execute loc s (.range ⟨0,[]⟩ (.copy src) (.const (.num .usize hi)) l h) =
      .ok (setSlot (setSlot s l (some (.num .usize k))) h (some (.num .usize hi))) := by
  have hiOK := constant s (size_fits fits)
  unfold Value.num at hiOK
  simp only [execute,copied idx,hiOK,Bind.bind,Except.bind,need,
    Value.num,arrayView source live,Value.elems]
  rw [if_neg (by simp [ne]),if_neg (by omega)]
  rfl

theorem putElement_ok (s : Frame) (small : x < 2^8) :
    putElement x s = .ok (setSlot s 0 (some (.num .u8 x))) := by
  simp only [putElement,execute,constant s (byte_fits small),Bind.bind,Except.bind,need]
  rfl

theorem putFirst_ok (source : s 0 = some (.array xs))
    (live : ∀ v ∈ xs, v.allowed .read = true) (active : 0 < xs.length) (small : x < 2^8) :
    putFirst x s = .ok (setSlot (setSlot s 1 (some (.num .usize 0))) 0
      (some (.array (xs.set 0 (.num .u8 x))))) := by
  let u := setSlot s 1 (some (.num .usize 0))
  have start := bounds_ok (k := 0) (dst := 1) ⟨5,0⟩ source live
    (constant s (ty := .usize) (v := 0) (by decide)) active
  have point : index u 1 = some 0 := uslot rfl (by decide)
  have base : u 0 = some (.array xs) := source
  have store : assign u ⟨0,[.index 1]⟩ (.num .u8 x) =
      some (setSlot u 0 (some (.array (xs.set 0 (.num .u8 x))))) := by
    simp [assign,view,base,descend,point,List.getElem?_eq_getElem active,View.child]
  simp only [putFirst,start,Bind.bind,Except.bind]
  change execute ⟨5,1⟩ u _ = _
  simp only [execute,constant u (byte_fits small),Bind.bind,Except.bind,need,store]
  rfl

theorem elementStep_ok (site : Nat) (source : s 0 = some (.array xs))
    (live : ∀ v ∈ xs, v.allowed .read = true) (idx : s src = some (.num .usize k))
    (inside : k < xs.length) (fits : k < 2^64) (small : x < 2^8) (temp : dst ≠ 0) :
    elementStep site src dst x s =
      .ok (setSlot (setSlot s dst (some (.num .usize k))) 0
        (some (.array (xs.set k (.num .u8 x))))) := by
  let t := setSlot s dst (some (.num .usize k))
  have checked := bounds_ok (dst := dst) ⟨6,site⟩ source live (copied idx) inside
  have base : t 0 = some (.array xs) := (slot_frame s _ (Ne.symm temp)).trans source
  have point : index t dst = some k := uslot (if_pos rfl) fits
  have saved := snapshot_element (seed := fun _ => none) (i := 0) base point
    (List.getElem?_eq_getElem inside) (live _ (List.getElem_mem inside))
  simp only [elementStep,checked,Bind.bind,Except.bind]
  exact runLoan_ok saved (putElement_ok _ small)
    (restore_element base point inside (if_pos rfl))

theorem windowStep_ok (site : Nat) (source : s 0 = some (.array xs))
    (live : ∀ v ∈ xs, v.allowed .read = true) (idx : s src = some (.num .usize k))
    (ord : k < hi) (bound : hi ≤ xs.length) (fits : hi < 2^64) (small : x < 2^8)
    (lo : l ≠ 0) (up : h ≠ 0) (ne : l ≠ h) :
    windowStep site src l h hi x s =
      .ok (setSlot (setSlot (setSlot s l (some (.num .usize k))) h (some (.num .usize hi))) 0
        (some (.array (xs.set k (.num .u8 x))))) := by
  let a : Range := ⟨l,h,k,hi⟩
  let t := setSlot (setSlot s l (some (.num .usize k))) h (some (.num .usize hi))
  have checked := range_ok ⟨6,site⟩ source live idx ord bound fits ne
  have base : t 0 = some (.array xs) := by simp [t,setSlot,Ne.symm lo,Ne.symm up,source]
  have left : index t l = some k := uslot (by simp [t,setSlot,ne]) (by omega)
  have right : index t h = some hi := uslot (if_pos rfl) fits
  have valid : a.Valid t 0 xs.length (a.slice xs) :=
    ⟨lo,up,left,right,Nat.le_of_lt ord,bound,Range.slice_length (a := a) (Nat.le_of_lt ord) bound⟩
  have readable : ∀ v ∈ a.slice xs, v.allowed .read = true :=
    fun v present => live v (List.mem_of_mem_drop (List.mem_of_mem_take present))
  have active : 0 < (a.slice xs).length := by rw [valid.size]; exact Nat.sub_pos_of_lt ord
  let ins : Frame := setSlot (fun _ => none) 0 (some (.array (a.slice xs)))
  let result : Frame := setSlot (setSlot ins 1 (some (.num .usize 0))) 0
    (some (.array ((a.slice xs).set 0 (.num .u8 x))))
  have saved : snapshot t (fun _ => none) [a.loan 0 0] = some ins :=
    snapshot_range base valid (allowed_all_iff.mpr readable)
  have writes : putFirst x ins = .ok result := putFirst_ok (if_pos rfl) readable active small
  have back := restore_first (out := result) (i := 0) (y := .num .u8 x)
    base valid ord (if_pos rfl)
  simp only [windowStep,checked,Bind.bind,Except.bind]
  exact runLoan_ok (g := a.loan 0 0) (site := site+1) saved writes back

end Makoto.S1.Loans
