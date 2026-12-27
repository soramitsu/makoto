import SharedHeapAlloc
import SharedHeapAlias

/-! Composition of assignment and scope-exit effects. The statements
    operate on the same external roots regardless of their list order. -/
namespace Makoto.S1.Raw.Full.SharedHeap
open Schema
set_option autoImplicit false
set_option maxHeartbeats 3000000

variable {s t : State} {i j dst : Nat} {aliases : List Nat} {c : Cell}
    {rs : List Entry} {e : Entry} {oracle : Heap.Oracle} {o : Schema.Operand}

def move (s : State) (src dst : Nat) : Option State := do
  guard (free s dst)
  let (.active j js c,rs) ← pick src s.cells | none
  return {s with cells := .active dst ((j::js).erase src) c::rs}

theorem moved (valid : Good s) (source : pick i s.cells = some (.active j aliases c,rs))
    (slot : free s dst = true) :
    let t := {s with cells := .active dst ((j::aliases).erase i) c::rs}
    move s i dst = some t ∧ Good t ∧ t.books.Perm s.books ∧
      (i::t.roots).Perm (dst::s.roots) := by
  obtain ⟨hit,roots,ids⟩ := focus source
  obtain ⟨fresh,hole⟩ := vacant slot
  have before := ((List.perm_cons_erase (show i ∈ j::aliases from hit)).append_right
    (rs.flatMap Entry.roots)).symm.trans roots
  have paid := (ids.append_left s.data.store.inventory).append_right s.data.stock
  have order := (List.Perm.swap dst i _).trans (before.cons dst)
  have distinct := order.nodup_iff.mpr (List.nodup_cons.mpr ⟨fresh,valid.unique⟩)
  refine ⟨by simp [move,slot,source,guard],⟨paid.nodup_iff.mpr valid.owners,
    (List.nodup_cons.mp distinct).2,?_⟩,paid,order⟩
  intro l hit
  rcases List.mem_cons.mp (order.mem_iff.mp (List.mem_cons_of_mem i hit)) with rfl | rest
  · exact hole
  · exact valid.holes _ rest

def Kept (s t : State) : Prop := Good t ∧ t.books.Perm s.books

theorem Kept.trans {u : State} (ab : Kept s t) (bc : Kept t u) : Kept s u :=
  ⟨bc.1,bc.2.trans ab.2⟩

theorem keptDrop (valid : Good s) (ok : drop s i = some t) : Kept s t := by
  simp only [drop,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,Prod.exists] at ok
  obtain ⟨_,_,found,rfl⟩ := ok
  obtain ⟨_,safe,books,_⟩ := dropped valid found
  exact ⟨safe,books⟩

theorem keptMove (valid : Good s) (ok : move s i dst = some t) : Kept s t := by
  simp only [move,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,Prod.exists] at ok
  obtain ⟨_,free',e,rs,picked,ok⟩ := ok
  cases e <;> try contradiction
  obtain ⟨_,post,books,_⟩ := moved valid picked free'
  cases ok
  exact ⟨post,books⟩

theorem keptAlias (valid : Good s) (ok : alias oracle s i dst = some t) : Kept s t := by
  simp only [alias,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,Prod.exists] at ok
  obtain ⟨_,free',e,rs,picked,ok⟩ := ok
  cases e <;> try contradiction
  obtain ⟨_,post,books,_⟩ := cloned valid picked free' oracle
  cases ok
  exact ⟨post,books⟩

theorem keptOpen (valid : Good s) (ok : expose s i dst = some t) : Kept s t := by
  simp only [expose,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,Prod.exists] at ok
  obtain ⟨_,free',e,rs,picked,ok⟩ := ok
  cases e with
  | active => contradiction
  | pending j v =>
    cases v <;> try contradiction
    have hit : i = j := List.mem_singleton.mp (selected picked).1
    subst j
    obtain ⟨_,post,books,_⟩ := exposed valid picked free'
    cases ok
    exact ⟨post,books⟩

theorem keptAlloc (valid : Good s) (ok : allocate oracle s dst o = some t) :
    Kept s t ∧ t.data.next = s.data.next+1 := by
  simp only [allocate,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,Prod.exists,
    Bool.and_eq_true] at ok
  obtain ⟨_,⟨slot,left⟩,x,m,read,ans⟩ := ok
  cases stock : s.data.stock with
  | cons id ids =>
    obtain ⟨ran,post,books,_,next⟩ := allocated valid slot left read stock oracle
    simp only [allocate,Option.bind_eq_bind,read,Option.bind_some,slot,left,Bool.and_true,
      guard,if_true] at ran
    rw [ans] at ran
    cases ran
    exact ⟨⟨post,books⟩,next⟩
  | nil =>
    simp only [Heap.run,stock] at ans
    split at ans <;> try contradiction
    cases ans
    have paid : (denied s dst x m).books.Perm s.books := by
      rw [List.perm_iff_count]
      intro a
      have count := (operandCount a read).1
      simp only [State.books,denied,Store.inventory,Store.ids,List.flatMap_cons,Entry.ids,
        List.nil_append,List.count_append] at count ⊢
      omega
    refine ⟨⟨valid.grow slot paid (.refl _) ?_,paid⟩,rfl⟩
    intro j hit hole
    have other : j ∉ Calls.moved o := by
      intro taken
      have no := List.all_eq_true.mp left j taken
      simp [hit] at no
    exact (Calls.operandSame other read).2.trans hole

end Makoto.S1.Raw.Full.SharedHeap
