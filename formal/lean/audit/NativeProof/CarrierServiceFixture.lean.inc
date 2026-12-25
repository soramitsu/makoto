
namespace ServiceFixture
open NativeProof.CarrierDefaults NativeProof.CarrierDeclarations
open MakotoPkg.m_sample

def sourceTypes : List Declaration := [
  .record 0 "sample::Buffer" [
    ("f_entries",.vector (.machineInt 128)), ("f_backup",.boxed (.vector (.machineInt 128))),
    ("f_enabled",.shared .boolean), ("f_counter",.atomic (.machineInt 64)), ("f_lock",.mutex .boolean),
    ("f_total",.bigInt), ("f_count",.bigUint)]]

def vector : Shape := .vector (.machineInt 128)
def buffer : Shape := .record "sample::Buffer" (.cons "f_entries" vector
  (.cons "f_backup" vector (.cons "f_enabled" .boolean (.cons "f_counter" .unit (.cons "f_lock" .unit
  (.cons "f_total" .bigInt (.cons "f_count" .bigUint .nil)))))))

theorem resolved : (qualified sourceTypes (.named 0)).map Subtype.val = some buffer := rfl

def encode (x : T_Buffer) : Value buffer :=
  (x.f_entries,x.f_backup,x.f_enabled,x.f_counter,x.f_lock,x.f_total,x.f_count,())

theorem compatible : encode (default : T_Buffer) =
    (instanceOf buffer (by simp [buffer,vector,valid,validFields])).default := rfl

theorem evaluated {v n} (accepted : ground buffer depth room = some (v,n)) :
    v = encode (default : T_Buffer) := by
  rw [compatible]
  exact (ground_default _ _ v accepted).symm

theorem first : (default : T_Message) = .v_Start default 0 := rfl
theorem present (x : T_Buffer) (v : Int) :
    field_Message_0_0 (.v_Start x v) = x ∧ field_Message_0_1 (.v_Start x v) = v := ⟨rfl,rfl⟩
theorem absent :
    field_Message_0_0 .v_Done = default ∧ field_Message_0_1 .v_Done = 0 := ⟨rfl,rfl⟩
theorem pair : (default : T_Pair).f_0 = false ∧
    (default : T_Pair).f_1 = (⟨[],0⟩ : Makoto.V2.Vec Int) := ⟨rfl,rfl⟩

-- The finite type-table theorem cannot resolve a self-reference. Check
-- this recursive carrier directly against the emitted Lean declarations.
theorem finiteModelExcludesNode :
    qualified [.record 3 "sample::Node" [
      ("f_word", .machineInt 8), ("f_tail", .option (.boxed (.named 3))),
      ("f_flag", .boolean)]] (.named 3) = none := rfl

theorem nodeDefault : (default : T_Node) =
    { f_word := 0, f_tail := none, f_flag := false } := rfl

def prepend (word : Int) (tail : T_Node) : T_Node :=
  { f_word := word, f_tail := some tail, f_flag := true }

theorem nodeFields (word : Int) (tail : T_Node) :
    (prepend word tail).f_word = word ∧ (prepend word tail).f_tail = some tail ∧
    (prepend word tail).f_flag = true := ⟨rfl,rfl,rfl⟩

theorem nodeNonempty (word : Int) (tail : T_Node) :
    prepend word tail ≠ default := by
  intro h
  have bad : some tail = none := congrArg T_Node.f_tail h
  cases bad

theorem nodeLeaf (word : Int) (flag : Bool) :
    wf_Node ⟨word, none, flag⟩ ↔ 0 ≤ word ∧ word ≤ 255 := by
  rw [wf_Node]

theorem nodeStep (word : Int) (tail : T_Node) :
    wf_Node (prepend word tail) ↔ (0 ≤ word ∧ word ≤ 255) ∧ wf_Node tail := by
  rw [prepend, wf_Node]

theorem nodeValid : wf_Node (prepend 255 default) := by
  rw [nodeStep, nodeDefault, nodeLeaf]
  decide

theorem nodeInvalidChild : ¬ wf_Node (prepend 7 (prepend 256 default)) := by
  rw [nodeStep, nodeStep, nodeDefault, nodeLeaf]
  decide

theorem treeDefault : (default : T_Tree) =
    { f_left := none, f_size := 0, f_right := none } := rfl

/-- A node of the tree, found by following links from the root. -/
inductive Within : T_Tree → T_Tree → Prop
  | root (t) : Within t t
  | left {t c s} (link : t.f_left = some c) (rest : Within c s) : Within t s
  | right {t c s} (link : t.f_right = some c) (rest : Within c s) : Within t s

-- Each optional link has its own case. A BigUint field is nonnegative.
theorem treeNone (v : Int) : wf_Tree ⟨none,v,none⟩ ↔ 0 ≤ v := by
  rw [wf_Tree]

theorem treeLeft (l : T_Tree) (v : Int) :
    wf_Tree ⟨some l,v,none⟩ ↔ wf_Tree l ∧ 0 ≤ v := by
  rw [wf_Tree]

theorem treeRight (v : Int) (r : T_Tree) :
    wf_Tree ⟨none,v,some r⟩ ↔ 0 ≤ v ∧ wf_Tree r := by
  rw [wf_Tree]

theorem treeBoth (l : T_Tree) (v : Int) (r : T_Tree) :
    wf_Tree ⟨some l,v,some r⟩ ↔ wf_Tree l ∧ 0 ≤ v ∧ wf_Tree r := by
  rw [wf_Tree]

/-- For every tree the emitted predicate checks every node exactly. -/
theorem treeNodes : (t : T_Tree) →
    (wf_Tree t ↔ ∀ s, Within t s → 0 ≤ s.f_size)
  | ⟨none,v,none⟩ => by
    rw [treeNone]
    refine ⟨fun h s w => ?_,fun h => h _ (.root _)⟩
    cases w with
    | root => exact h
    | left link => cases link
    | right link => cases link
  | ⟨some l,v,none⟩ => by
    rw [treeLeft,treeNodes l]
    refine ⟨fun h s w => ?_,fun h => ⟨fun s w => h s (.left rfl w),h _ (.root _)⟩⟩
    cases w with
    | root => exact h.2
    | left link rest => cases link; exact h.1 s rest
    | right link => cases link
  | ⟨none,v,some r⟩ => by
    rw [treeRight,treeNodes r]
    refine ⟨fun h s w => ?_,fun h => ⟨h _ (.root _),fun s w => h s (.right rfl w)⟩⟩
    cases w with
    | root => exact h.1
    | left link => cases link
    | right link rest => cases link; exact h.2 s rest
  | ⟨some l,v,some r⟩ => by
    rw [treeBoth,treeNodes l,treeNodes r]
    refine ⟨fun h s w => ?_,
      fun h => ⟨fun s w => h s (.left rfl w),h _ (.root _),fun s w => h s (.right rfl w)⟩⟩
    cases w with
    | root => exact h.2.1
    | left link rest => cases link; exact h.1 s rest
    | right link rest => cases link; exact h.2.2 s rest

/-- The checker's one-layer unfolding equals the emitted definition. -/
theorem nodeGuard : guardNode := by
  rintro ⟨word,_ | tail,flag⟩ <;> rw [wf_Node] <;>
    simp only [reduceCtorEq,Option.some.injEq,false_implies,implies_true,forall_eq',and_true]

theorem treeGuard : guardTree := by
  rintro ⟨_ | l,v,_ | r⟩ <;> rw [wf_Tree] <;>
    simp only [reduceCtorEq,Option.some.injEq,false_implies,implies_true,forall_eq',true_and,and_true]

theorem treeValid : wf_Tree ⟨some default, 2, some default⟩ := by
  rw [treeBoth, treeDefault, treeNone]
  decide

theorem treeInvalidChildren :
    ¬ wf_Tree ⟨some ⟨none, -1, none⟩, 0, some default⟩ ∧
    ¬ wf_Tree ⟨some default, 0, some ⟨none, -1, none⟩⟩ := by
  rw [treeBoth, treeBoth, treeDefault, treeNone, treeNone]
  decide

end ServiceFixture

run_cmd
  for name in [`NativeProof.CarrierDefaults.vector_default,
      `ServiceFixture.resolved, `ServiceFixture.compatible, `ServiceFixture.evaluated,
      `ServiceFixture.first, `ServiceFixture.present, `ServiceFixture.absent, `ServiceFixture.pair,
      `ServiceFixture.finiteModelExcludesNode, `ServiceFixture.nodeDefault,
      `ServiceFixture.nodeFields, `ServiceFixture.nodeNonempty,
      `ServiceFixture.nodeLeaf, `ServiceFixture.nodeStep,
      `ServiceFixture.nodeValid, `ServiceFixture.nodeInvalidChild,
      `ServiceFixture.treeDefault, `ServiceFixture.treeNone, `ServiceFixture.treeLeft,
      `ServiceFixture.treeRight, `ServiceFixture.treeBoth, `ServiceFixture.treeNodes,
      `ServiceFixture.treeValid, `ServiceFixture.treeInvalidChildren, `ServiceFixture.nodeGuard, `ServiceFixture.treeGuard,
      `service0, `service1, `service2, `service3, `service4, `service5] do
    checkNativeProofAxioms name
