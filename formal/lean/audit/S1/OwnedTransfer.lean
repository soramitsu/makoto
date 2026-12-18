import Owned

/-! Binding a whole-root loan takes each exclusive word out of the caller
and leaves its slot unavailable. For legal arguments, collecting the values
in formal order agrees with reading them from the original caller state. -/
namespace Makoto.S1.Owned
open Bridge

variable {mutable : Nat → Bool} {params : List Schema.ParamMode} {args : List Actual}
    {dst : Option Nat} {k i : Nat} {s out entry held : State} {v : Int}

theorem decode_mut {a : Schema.Arg} :
    decode a = some ⟨.RefMut,.reg i⟩ ↔ a = .Mut ⟨i,[]⟩ := by
  constructor
  · intro eq
    unfold decode at eq
    split at eq <;> simp [Option.bind_eq_some_iff] at eq <;> cases eq <;> rfl
  · rintro rfl; rfl

theorem decode_shared {a : Schema.Arg} :
    decode a = some ⟨.Ref,.reg i⟩ ↔ a = .Shared ⟨i,[]⟩ := by
  constructor
  · intro eq
    unfold decode at eq
    split at eq <;> simp [Option.bind_eq_some_iff] at eq <;> cases eq <;> rfl
  · rintro rfl; rfl

/-- Every edit targets a fresh root and consumes the next exclusive
formal. Intervening shared arguments need no restoration. -/
theorem disjoint (ok : legal mutable params args dst = true) :
    (edits args).Pairwise (fun x y => x.1 < y.1 ∧ x.2 ≠ y.2) := by
  have slots : (edits args).Pairwise (fun x y => x.1 < y.1) := by
    rw [edits,List.pairwise_filterMap]
    have order : args.zipIdx.Pairwise (fun x y => x.2 < y.2) := by
      rw [List.pairwise_iff_getElem]
      intro x y _ _ lt
      simpa only [List.getElem_zipIdx,Nat.zero_add] using lt
    apply order.imp
    rintro ⟨⟨ma,va⟩,x⟩ ⟨⟨mb,vb⟩,y⟩ lt a eq b eq'
    cases ma <;> cases va <;> cases eq
    cases mb <;> cases vb <;> cases eq'
    exact lt
  refine slots.imp_of_mem ?_
  rintro ⟨k,i⟩ ⟨j,l⟩ a b lt
  refine ⟨lt,?_⟩
  change i ≠ l
  rintro rfl
  exact (Nat.ne_of_lt lt) (unique ok b a)

private def takeSlot (s : State) (i : Nat) : State :=
  fun j => if j = i then none else s j

private def takeArg (s : State) : Actual → State
  | ⟨.RefMut,.reg i⟩ => takeSlot s i
  | _ => s

def paused (args : List Actual) (s : State) : State := fun i =>
  if (⟨.RefMut,.reg i⟩ : Actual) ∈ args then none else s i

private theorem paused_cons (s : State) (a : Actual) (as : List Actual) :
    paused as (takeArg s a) = paused (a :: as) s := by
  funext i
  rcases a with ⟨m,r⟩
  cases m <;> cases r <;> simp [paused,takeArg,takeSlot] <;> grind

theorem suspended (mem : (k,i) ∈ edits args) : paused args s i = none :=
  if_pos (List.mem_of_getElem? (edit_iff.mp mem))

theorem available (safe : ∀ k, (k,i) ∉ edits args) : paused args s i = s i := by
  apply if_neg
  intro mem
  obtain ⟨k,atK⟩ := List.mem_iff_getElem?.mp mem
  exact safe k (edit_iff.mpr atK)

private def NoAliases (as : List Actual) :=
  ∀ (k j i : Nat) (a : Actual), as[k]? = some ⟨.RefMut,.reg i⟩ →
    as[j]? = some a → a.value = .reg i → j = k

private theorem NoAliases.tail {a : Actual} (ok : NoAliases (a :: args)) : NoAliases args := by
  intro k j i b atK atJ hit
  exact Nat.succ.inj (ok (k+1) (j+1) i b atK atJ hit)

private theorem read_tail {a : Actual} (ok : NoAliases (a :: args)) (b : Actual) (mem : b ∈ args) :
    initialized (takeArg s a) b.value = initialized s b.value ∧
      read (takeArg s a) b.value = read s b.value := by
  unfold takeArg
  split
  · rename_i i
    cases eq : b.value with
    | reg j =>
      have ne : j ≠ i := by
        rintro rfl
        obtain ⟨n,atN⟩ := List.mem_iff_getElem?.mp mem
        exact Nat.succ_ne_zero n (ok 0 (n+1) j b rfl atN eq)
      simp [initialized,Bridge.read,takeSlot,ne]
    | _ => exact ⟨rfl,rfl⟩
  · exact ⟨rfl,rfl⟩

private def collect : List Actual → State → Option (List Int × State)
  | [], s => some ([],s)
  | a :: as,s => do
    guard (initialized s a.value)
    let (xs,t) ← collect as (takeArg s a)
    return (read s a.value :: xs,t)

def prepare (args : List Actual) (s : State) : Option (State × State) :=
  (collect args s).map fun (xs,t) => (initial xs,t)

private theorem collect_iff {xs : List Int} (ok : NoAliases args) :
    collect args s = some (xs,held) ↔
      (∀ a ∈ args, initialized s a.value = true) ∧
        xs = (args.map Actual.value).map (read s) ∧ held = paused args s := by
  induction args generalizing s xs with
  | nil =>
    have eq : paused [] s = s := by funext i; simp [paused]
    simp [collect,eq]
    exact fun _ => eq_comm
  | cons a as ih =>
    have same := read_tail (s := s) ok
    have inputs : (∀ b ∈ as, initialized (takeArg s a) b.value = true) ↔
        (∀ b ∈ as, initialized s b.value = true) :=
      ⟨fun h b m => (same b m).1 ▸ h b m,fun h b m => (same b m).1.symm ▸ h b m⟩
    have values : (as.map Actual.value).map (read (takeArg s a)) =
        (as.map Actual.value).map (read s) := by
      rw [List.map_map,List.map_map]
      exact List.map_congr_left (fun b m => (same b m).2)
    simp only [collect,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq,Prod.mk.injEq,List.map_cons,List.forall_mem_cons]
    constructor
    · rintro ⟨_,ready,⟨ys,t⟩,rest,rfl,rfl⟩
      obtain ⟨okTail,eq,frame⟩ := (ih ok.tail).mp rest
      exact ⟨⟨by simpa [guard] using ready,inputs.mp okTail⟩,
        congrArg _ (eq.trans values),frame.trans (paused_cons _ _ _)⟩
    · rintro ⟨⟨ready,tail⟩,rfl,rfl⟩
      exact ⟨(),by simp [guard,ready],_,(ih ok.tail).mpr
        ⟨inputs.mpr tail,values.symm,(paused_cons _ _ _).symm⟩,rfl,rfl⟩

theorem prepare_iff (ok : legal mutable params args dst = true) :
    prepare args s = some (entry,held) ↔
      (∀ a ∈ args, initialized s a.value = true) ∧
        entry = actual s (args.map Actual.value) ∧ held = paused args s := by
  have no : NoAliases args := fun _ _ _ _ h => exclusive ok (edit_iff.mpr h)
  rw [prepare,Option.map_eq_some_iff]
  constructor
  · rintro ⟨⟨xs,t⟩,done,eq⟩
    cases eq
    obtain ⟨ready,rfl,frame⟩ := (collect_iff no).mp done
    exact ⟨ready,rfl,frame⟩
  · rintro ⟨ready,rfl,rfl⟩
    exact ⟨_,(collect_iff no).mpr ⟨ready,rfl,rfl⟩,rfl⟩

-- Transfer each loan back into its vacant slot and invalidate the
-- corresponding callee slot before attempting the next transfer.
private def release : List (Nat × Nat) → State → State → Option (State × State)
  | [],t,u => some (t,u)
  | (k,i) :: es,t,u => do
    guard (t i).isNone
    let x ← u k
    release es (set t i x) (takeSlot u k)

def finish (args : List Actual) (dst : Option Nat) (held out : State) (v : Int) :
    Option (State × State) := do
  let (t,u) ← release (edits args) held out
  return ((match dst with | none => t | some i => set t i v),u)

private theorem release_ok {es : List (Nat × Nat)}
    (apart : es.Pairwise (fun x y => x.1 < y.1 ∧ x.2 ≠ y.2))
    (vacant : ∀ k i, (k,i) ∈ es → held i = none)
    (ready : ∀ k i, (k,i) ∈ es → (out k).isSome = true) :
    ∃ t u, release es held out = some (t,u) ∧
      (∀ k i, (k,i) ∈ es → t i = out k ∧ u k = none) ∧
      (∀ i, (∀ k, (k,i) ∉ es) → t i = held i) ∧
      (∀ k, (∀ i, (k,i) ∉ es) → u k = out k) := by
  induction es generalizing held out with
  | nil => exact ⟨held,out,rfl,by simp,fun _ _ => rfl,fun _ _ => rfl⟩
  | cons e es ih =>
    obtain ⟨k,i⟩ := e
    obtain ⟨fresh,tail⟩ := List.pairwise_cons.mp apart
    have off : ∀ j l, (j,l) ∈ es → k ≠ j ∧ i ≠ l := fun _ _ mem =>
      ⟨Nat.ne_of_lt (fresh _ mem).1,(fresh _ mem).2⟩
    obtain ⟨x,atK⟩ := Option.isSome_iff_exists.mp (ready k i List.mem_cons_self)
    have frame : ∀ j l, (j,l) ∈ es → takeSlot out k j = out j :=
      fun j l mem => if_neg (off j l mem).1.symm
    obtain ⟨t,u,done,write,same,left⟩ := ih (held := set held i x) (out := takeSlot out k) tail
      (fun j l mem => (if_neg (off j l mem).2.symm).trans
        (vacant j l (List.mem_cons_of_mem _ mem)))
      (fun j l mem => by rw [frame j l mem]; exact ready j l (List.mem_cons_of_mem _ mem))
    refine ⟨t,u,?_,?_,?_,?_⟩
    · simp [release,guard,vacant k i List.mem_cons_self,atK,done]
    · intro j l mem
      rcases List.mem_cons.mp mem with eq | tailMem
      · cases eq
        rw [same i (fun j h => (off j i h).2 rfl),left k (fun l h => (off k l h).1 rfl)]
        simp [Bridge.set,takeSlot,atK]
      · rw [← frame j l tailMem]
        exact write j l tailMem
    · intro l safe
      have ne : l ≠ i := fun eq => safe k (by rw [eq]; exact List.mem_cons_self)
      exact (same l (fun j h => safe j (List.mem_cons_of_mem _ h))).trans (if_neg ne)
    · intro j safe
      have ne : j ≠ k := fun eq => safe i (by rw [eq]; exact List.mem_cons_self)
      exact (left j (fun l h => safe l (List.mem_cons_of_mem _ h))).trans (if_neg ne)

theorem transfer (ok : legal mutable params args dst = true)
    (ready : ∀ a ∈ args, initialized s a.value = true)
    (returned : ∀ k i, (k,i) ∈ edits args → (out k).isSome = true) (v : Int) :
    prepare args s = some (actual s (args.map Actual.value),paused args s) ∧
    ∃ drained, finish args dst (paused args s) out v = some (resume args dst s out v,drained) ∧
      (∀ k i, (k,i) ∈ edits args → paused args s i = none ∧ drained k = none) := by
  obtain ⟨t,u,done,write,same,_⟩ := release_ok (held := paused args s)
    (disjoint ok) (fun _ _ mem => suspended mem) returned
  have eq : t = restore args s out := by
    funext i
    by_cases mem : ∃ k, (k,i) ∈ edits args
    · obtain ⟨k,hit⟩ := mem
      exact (write k i hit).1.trans (restored ok hit).symm
    · have off := not_exists.mp mem
      exact (same i off).trans ((available off).trans (preserved off).symm)
  refine ⟨(prepare_iff ok).mpr ⟨ready,rfl,rfl⟩,u,?_,
    fun k i mem => ⟨suspended mem,(write k i mem).2⟩⟩
  rw [finish,done,eq]
  cases dst <;> rfl

end Makoto.S1.Owned
