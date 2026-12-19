import CrossBody

/-! Both additions and ranges are executed before entering the helper.
If allocation succeeds, the selected arm empties the option slot and
the mixed call consumes the payload. Denial returns the original frame. -/
namespace Makoto.S1.Cross

variable {q : Shape} {s : Frame} {xs : List Value} {src dst k m : Nat} {x : Int}

private theorem size_copy (slot : s src = some (.num .usize k)) :
    operand s (.copy src) = some (.num .usize k,s) := by
  simp [operand,readSlot,slot,Value.num,Value.allowed,guard]

private theorem fits (small : k < 2^64) : Ty.usize.Fits k := by
  change (0 : Int) ≤ k ∧ (k : Int) ≤ 18446744073709551615
  omega

private theorem constant (s : Frame) (small : k < 2^64) :
    operand s (.const (.num .usize k)) = some (.num .usize k,s) := by
  simp [operand,Value.num,Value.literal,fits small]

private theorem at_index (slot : s src = some (.num .usize k)) (small : k < 2^64) :
    index s src = some k := by
  simp [index,slot,Value.num,fits small,guard]

private theorem add_ok (loc : Site) (slot : s src = some (.num .usize k)) (small : k+m < 2^64) :
    execute loc s (.bind dst (.binary .add (.copy src) (.const (.num .usize m)))) =
      .ok (setSlot s dst (some (.num .usize (k+m : Nat)))) := by
  simp only [execute,eval,size_copy slot,constant s (show m < 2^64 by omega),need,Bind.bind,Except.bind]
  change (do
    let (x,t) ← (do
      let n ← checked loc .usize ((k : Int) + (m : Int))
      pure (Value.scalar n,s))
    pure (setSlot t dst (some x))) = _
  rw [← Int.natCast_add,checked,if_pos (fits small)]
  rfl

private theorem range_ok {l h : Operand} (loc : Site) (dst : Nat)
    (lo : operand s l = some (.num .usize k,s)) (hi : operand s h = some (.num .usize m,s))
    (root : s 0 = some (.array xs)) (live : ∀ v ∈ xs, v.allowed .read = true)
    (order : k ≤ m) (stop : m ≤ xs.length) :
    execute loc s (.range ⟨0,[]⟩ l h dst (dst+1)) =
      .ok (setSlot (setSlot s dst (some (.num .usize k))) (dst+1) (some (.num .usize m))) := by
  have read : readView s ⟨0,[]⟩ = some ⟨.array xs,some⟩ := by
    simp [readView,view,root,descend,Value.allowed,Loans.allowed_all_iff.mpr live]
  simp only [execute,lo,hi,Bind.bind,Except.bind,need,Value.num,read,Value.elems]
  rw [if_neg (by simp),if_neg (by omega)]
  rfl

theorem bounds_ok (site : Nat) (cursor : s src = some (.num .usize k))
    (root : s 0 = some (.array xs)) (early : src < dst)
    (live : ∀ a ∈ xs, a.allowed .read = true) (small : xs.length < 2^64)
    (apart : q.first ≤ q.gap) (inside : k + q.gap < q.hi) (bound : q.hi ≤ xs.length) :
    ∃ u, q.bounds site src dst s = some u ∧ Checked q u dst k ∧
      ∀ j, j < dst ∨ dst+6 ≤ j → u j = s j := by
  let t := setSlot s dst (some (.num .usize (k+q.first : Nat)))
  let u := setSlot (setSlot t (dst+1) (some (.num .usize k)))
    (dst+2) (some (.num .usize (k+q.first : Nat)))
  let w := setSlot u (dst+3) (some (.num .usize (k+q.gap : Nat)))
  let z := setSlot (setSlot w (dst+4) (some (.num .usize (k+q.gap : Nat))))
    (dst+5) (some (.num .usize q.hi))
  have a := add_ok (dst := dst) ⟨6,site⟩ cursor (show k+q.first < 2^64 by omega)
  have same (i : Nat) (lt : i < dst) : t i = s i ∧ u i = s i ∧ w i = s i := by
    simp [w,u,t,setSlot,show i ≠ dst by omega,show i ≠ dst+1 by omega,
      show i ≠ dst+2 by omega,show i ≠ dst+3 by omega]
  have b := range_ok ⟨6,site+1⟩ (dst+1) (size_copy ((same src early).1.trans cursor))
    (size_copy (show t dst = some (.num .usize (k+q.first : Nat)) from if_pos rfl))
    ((same 0 (by omega)).1.trans root) live (by omega) (by omega)
  have c := add_ok (dst := dst+3) ⟨6,site+2⟩ ((same src early).2.1.trans cursor)
    (show k+q.gap < 2^64 by omega)
  have d := range_ok ⟨6,site+3⟩ (dst+4)
    (size_copy (show w (dst+3) = some (.num .usize (k+q.gap : Nat)) from if_pos rfl))
    (constant w (show q.hi < 2^64 by omega)) ((same 0 (by omega)).2.2.trans root) live
    (by omega) bound
  refine ⟨z,?_,?_,?_⟩
  · simp only [w,u,t,Nat.add_assoc,Nat.reduceAdd] at b c d
    simp only [Shape.bounds,a,b,c,d,Except.toOption,Bind.bind,Option.bind,z,w,u,t]
  · constructor <;> apply at_index <;> first | omega | simp [z,w,u,t,setSlot]
  · intro j away
    simp [z,w,u,t,setSlot,show j ≠ dst by omega,show j ≠ dst+1 by omega,
      show j ≠ dst+2 by omega,show j ≠ dst+3 by omega,show j ≠ dst+4 by omega,
      show j ≠ dst+5 by omega]

private theorem move_option (empty : s dst = none) {y : Option Value}
    (allowed : (Value.optional y).allowed .read = true) :
    operand (setSlot s dst (some (.optional y))) (.move dst) = some (.optional y,s) := by
  have clear : setSlot (setSlot s dst (some (.optional y))) dst none = s := by
    funext j
    by_cases h : j = dst <;> simp [setSlot,h,empty]
  have opt : setSlot s dst (some (.optional y)) dst = some (.optional y) := if_pos rfl
  simp [operand,readSlot,opt,allowed,guard,Value.mustCopy,clear]

private theorem install_box (empty : s (dst+1) = none) (v : Value) :
    Switch.install (.move dst) (.bind 1 [some (dst+1)]) (.optional (some v)) s =
      some (setSlot s (dst+1) (some v)) := by
  simp [Switch.install,Switch.targets,Switch.fields,Switch.bindFields]
  change (match s (dst+1) with | none => true | some old => old.allowed .copy) = true
  rw [empty]

theorem allocate_ok (slot : s 2 = some (.num .u8 x))
    (empty : s dst = none ∧ s (dst+1) = none) :
    allocate dst s true = some (true,setSlot s (dst+1) (some (.box (.num .u8 x)))) ∧
    allocate dst s false = some (false,s) := by
  have ok := move_option (y := some (.box (.num .u8 x))) empty.1 rfl
  have no := move_option (y := none) empty.1 rfl
  constructor
  · simp [allocate,copy_x slot,Heap.run,ok,Switch.acceptsPattern,Value.tag,install_box empty.2]
  · simp [allocate,copy_x slot,Heap.run,no,Switch.acceptsPattern,Value.tag,guard]
    rfl

theorem Shape.step_ok {q : Shape} {s : Frame} {xs : List Value} {k src dst : Nat} {x : Int}
    (site : Nat) (grant : Bool) (cursor : s src = some (.num .usize k))
    (slot : s 2 = some (.num .u8 x)) (root : s 0 = some (.array xs))
    (early : src < dst) (fresh : 2 < dst) (size : xs.length = q.n)
    (live : ∀ a ∈ xs, a.allowed .read = true)
    (copyable : ∀ a ∈ xs, a.allowed .copy = true)
    (small : q.n < 2^64) (first : 0 < q.first) (apart : q.first ≤ q.gap)
    (inside : k + q.gap < q.hi) (bound : q.hi ≤ q.n) (pos : q.pos = 0)
    (safe : q.source = .value 2 ∨ q.source = .get 1 0 ∨
      q.source = .take 3 ∨ q.source = .drop 2 3)
    (vacant : q.boxed = true → s dst = none ∧ s (dst+1) = none) :
    ∃ t, q.step site src dst s grant = some t ∧ t 0 = some (.array (q.changed xs k x grant)) ∧
      (∀ j, j ≠ 0 → (j < dst ∨ dst + (if q.boxed then 8 else 6) ≤ j) → t j = s j) ∧
      (q.boxed = true → t dst = none ∧ t (dst+1) = none) := by
  have short : xs.length < 2^64 := by omega
  have stop : q.hi ≤ xs.length := by omega
  cases mode : q.boxed with
  | false =>
    obtain ⟨u,run,checked,frame⟩ := bounds_ok site cursor root early live short apart inside stop
    obtain ⟨t,_,_,invoke,_,_,_,result,fixed,_⟩ := invoke_ok checked
      ((frame 0 (by omega)).trans root) ((frame 2 (by omega)).trans slot)
      (by simp [mode]) (by simp [mode]) live copyable first apart inside stop pos safe
    refine ⟨t,?_,?_,?_,by simp⟩
    · simp [step,mode,run,invoke]
    · simpa [changed,mode] using result
    · intro j nz away
      rw [fixed j nz (by simp [mode]),frame j (by simpa using away)]
  | true =>
    have empty := vacant mode
    obtain ⟨yes,no⟩ := allocate_ok slot empty
    cases grant with
    | false =>
      exact ⟨s,by simp [step,mode,no],by simpa [changed,mode] using root,
        fun _ _ _ => rfl,fun _ => empty⟩
    | true =>
      let v := setSlot s (dst+1) (some (.box (.num .u8 x)))
      have same (j : Nat) (ne : j ≠ dst+1) : v j = s j := slot_frame _ _ ne
      obtain ⟨u,run,checked,frame⟩ := bounds_ok (dst := dst+2) (site+2)
        ((same src (by omega)).trans cursor) ((same 0 (by omega)).trans root)
        (by omega) live short apart inside stop
      have before (i : Nat) (lt : i ≤ dst) : u i = s i :=
        (frame _ (by omega)).trans (same _ (by omega))
      have box : u (dst+2-1) = some (.box (.num .u8 x)) := by
        rw [frame _ (by omega)]
        exact if_pos rfl
      obtain ⟨t,_,_,invoke,_,_,_,result,fixed,moved⟩ := invoke_ok checked
        ((before 0 (by omega)).trans root) ((before 2 (by omega)).trans slot)
        (fun _ => by omega) (fun _ => box) live copyable first apart inside stop pos safe
      refine ⟨t,?_,?_,?_,?_⟩
      · simp [step,mode,yes,show setSlot s (dst+1) (some (.box (.num .u8 x))) = v from rfl,
          run,invoke]
      · simpa [changed] using result
      · intro j nz away
        simp only [if_true] at away
        rw [fixed j nz (by intros; omega),frame j (by omega),same j (by omega)]
      · intro _
        exact ⟨(fixed _ (by omega) (by intros; omega)).trans ((before _ (by omega)).trans empty.1),
          (moved mode).2.2⟩

end Makoto.S1.Cross
