import HeapEval

/-! Relate the actual Core predicates to the oracle-independent heap
interface. The directions from clauses to the interface also exclude
unintentionally stronger assumptions in the control proof. -/
namespace Makoto.S1.Heap.Contracts

open Schema
variable {α : Type} {op : Call α} {t : Ty} {s : String} {f : Func} {r : Reply α}

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

theorem available (h : record t s (tag op) = some f) : declared op = true := by
  rw [← coverage op t s, h]
  rfl

theorem requires_iff (h : record t s (tag op) = some f) :
    Requires f op ↔ Pre op := by
  cases op <;> cases h
  case vecPush v x =>
    change v.Wf ∧ v.elems.length < v.cap ∧ True ↔ v.Wf ∧ v.elems.length < v.cap
    exact and_congr_right fun _ => (and_true _).to_iff
  case vecRemove v i =>
    change (v.Wf ∧ i ≤ usizeMax) ∧ i < v.elems.length ∧ True ↔ v.Wf ∧ i < v.elems.length
    exact ⟨fun h => ⟨h.1.1, h.2.1⟩, fun ⟨wf,lt⟩ =>
      ⟨⟨wf, Nat.le_trans (Nat.le_of_lt lt) (Nat.le_trans wf.1 wf.2)⟩,lt,trivial⟩⟩
  case vecExtendFromSlice v xs =>
    change (v.Wf ∧ xs.length ≤ usizeMax) ∧ v.elems.length + xs.length ≤ v.cap ∧ True ↔
      v.Wf ∧ v.elems.length + xs.length ≤ v.cap
    exact ⟨fun h => ⟨h.1.1, h.2.1⟩, fun ⟨wf,fit⟩ =>
      ⟨⟨wf, Nat.le_trans (Nat.le_trans (Nat.le_add_left _ _) fit) wf.2⟩,fit,trivial⟩⟩
  case sliceSwap xs i j =>
    change (xs.length ≤ usizeMax ∧ i ≤ usizeMax ∧ j ≤ usizeMax) ∧
      i < xs.length ∧ j < xs.length ∧ True ↔ xs.length ≤ usizeMax ∧ i < xs.length ∧ j < xs.length
    exact ⟨fun h => ⟨h.1.1,h.2.1,h.2.2.1⟩, fun ⟨le,hi,hj⟩ =>
      ⟨⟨le,Nat.le_trans (Nat.le_of_lt hi) le,Nat.le_trans (Nat.le_of_lt hj) le⟩,hi,hj,trivial⟩⟩
  all_goals exact (and_true _).to_iff

theorem typed (h : record t s (tag op) = some f) (post : Post op r) : Shape op r := by
  have eq := post.2
  cases op <;> cases h <;> simp only at eq
  all_goals
    first
    | subst r
    | obtain ⟨_, _, rfl, _⟩ := eq
    | obtain ⟨_, _, rfl⟩ := eq
    | obtain ⟨_, _, _, _, rfl, _⟩ := eq
    | obtain ⟨_, rfl, _⟩ := eq
    constructor

private theorem contents (w : Vec α) (xs : List α) (cap : Nat) :
    w.elems = xs ∧ w.cap = cap ∧ True ↔ w = ⟨xs,cap⟩ := by
  cases w
  simp

private theorem remove_iff (v w : Vec α) (i : Nat) (x : α) (hi : i < v.elems.length) :
    (compare .Eq (.elem x) (item (.seq v.elems) (.num i)) ∧
      compare .Eq (.seq w.elems)
        (concat (window (.seq v.elems) (.num 0) (.num i))
          (window (.seq v.elems) (.num (i + 1)) (.num v.elems.length))) ∧ w.cap = v.cap ∧ True) ↔
      ∃ z, v.elems[i]? = some z ∧
        Reply.removed x w = .removed z ⟨v.elems.take i ++ v.elems.drop (i+1),v.cap⟩ := by
  have fits : i + 1 ≤ v.elems.length := hi
  simp [item, hi, window, concat, fits, Nat.le_of_lt hi, compare]
  cases w
  simp

private theorem swap_iff (xs ys : List α) (i j : Nat) (hi : i < xs.length) (hj : j < xs.length) :
    (ys.length = xs.length ∧
      compare .Eq (.seq ys)
        (update (update (.seq xs) (.num i) (item (.seq xs) (.num j)))
          (.num j) (item (.seq xs) (.num i))) ∧ True) ↔
      ∃ x y, xs[i]? = some x ∧ xs[j]? = some y ∧
        Reply.slice ys = .slice ((xs.set i y).set j x) ∧
          ((xs.set i y).set j x).length = xs.length := by
  simp [compare, item, update, hi, hj]
  exact fun eq => by simp [eq]

private theorem precise (h : record t s (tag op) = some f)
    (pre : Pre op) (shape : Shape op r) :
    r.Wf ∧ clauses (exit op r) f.ensures ↔ Post op r := by
  apply and_congr_right
  intro _wf
  cases shape <;> cases h
  case h.new.refl v =>
    change v.elems = [] ∧ v.cap = 0 ∧ True ↔ Reply.fresh v = .fresh ⟨[],0⟩
    rw [Reply.fresh.injEq]
    exact contents _ _ _
  case h.reserve.refl v n stride ok w =>
    change w.elems = v.elems ∧ (ok = true → v.elems.length + n ≤ w.cap) ∧
      ((!ok) = true → w.cap = v.cap) ∧ True ↔
      ∃ b u, Reply.reserved ok w = .reserved b u ∧ u.elems = v.elems ∧
        (b = true → v.elems.length + n ≤ u.cap) ∧ (b = false → u.cap = v.cap)
    cases ok <;> simp
  case h.push.refl v x w =>
    change w.elems = v.elems ++ [x] ∧ w.cap = v.cap ∧ True ↔
      Reply.changed w = .changed ⟨v.elems ++ [x],v.cap⟩
    rw [Reply.changed.injEq]
    exact contents _ _ _
  case h.extend.refl v xs w =>
    change w.elems = v.elems ++ xs ∧ w.cap = v.cap ∧ True ↔
      Reply.changed w = .changed ⟨v.elems ++ xs,v.cap⟩
    rw [Reply.changed.injEq]
    exact contents _ _ _
  case h.remove.refl v i x w => exact remove_iff v w i x pre.2
  case h.swap.refl xs i j ys => exact swap_iff xs ys i j pre.2.1 pre.2.2
  case h.capacity.refl v n =>
    change n = v.cap ∧ True ↔ Reply.capacity (α := α) n = .capacity v.cap
    simp
  case h.replace.refl a x r y =>
    change r = a ∧ y = x ∧ True ↔ Reply.replaced r y = .replaced a x
    simp
  case h.clone.refl x y =>
    change y = x ∧ True ↔ Reply.cloned y = .cloned x
    simp
  case h.box.refl x z | h.shared.refl x z =>
    cases z with
    | none =>
      change Datum.bit (α := α) true = .bit true ∧ True ↔
        ∃ a, Reply.allocated none = .allocated a ∧ ∀ y, a = some y → y = x
      simp
    | some y =>
      change y = x ∧ True ↔
        ∃ a, Reply.allocated (some y) = .allocated a ∧ ∀ b, a = some b → b = x
      simp

theorem ensures_iff (h : record t s (tag op) = some f) (pre : Pre op) :
    Ensures f op r ↔ Post op r :=
  ⟨fun ok => (precise h pre ok.1).mp ok.2, fun ok =>
    ⟨typed h ok, (precise h pre (typed h ok)).mpr ok⟩⟩

end Makoto.S1.Heap.Contracts
