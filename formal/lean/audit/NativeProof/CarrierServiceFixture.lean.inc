
namespace ServiceFixture
open NativeProof.CarrierDefaults NativeProof.CarrierDeclarations
open MakotoPkg.m_sample

def sourceTypes : List Declaration := [
  .record 0 "sample::Buffer" [
    ("f_entries",.vector (.machineInt 128)), ("f_backup",.boxed (.vector (.machineInt 128))),
    ("f_enabled",.shared .boolean), ("f_counter",.atomic (.machineInt 64)), ("f_lock",.mutex .boolean)]]

def vector : Shape := .vector (.machineInt 128)
def buffer : Shape := .record "sample::Buffer" (.cons "f_entries" vector
  (.cons "f_backup" vector (.cons "f_enabled" .boolean (.cons "f_counter" .unit (.cons "f_lock" .unit .nil)))))

theorem resolved : (qualified sourceTypes (.named 0)).map Subtype.val = some buffer := rfl

def encode (x : T_Buffer) : Value buffer :=
  (x.f_entries,x.f_backup,x.f_enabled,x.f_counter,x.f_lock,())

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

end ServiceFixture

run_cmd
  for name in [`NativeProof.CarrierDefaults.vector_default,
      `ServiceFixture.resolved, `ServiceFixture.compatible, `ServiceFixture.evaluated,
      `ServiceFixture.first, `ServiceFixture.present, `ServiceFixture.absent, `ServiceFixture.pair,
      `ServiceFixture.finiteModelExcludesNode, `ServiceFixture.nodeDefault,
      `ServiceFixture.nodeFields, `ServiceFixture.nodeNonempty,
      `ServiceFixture.nodeLeaf, `ServiceFixture.nodeStep,
      `ServiceFixture.nodeValid, `ServiceFixture.nodeInvalidChild,
      `service0, `service1, `service2, `service3, `service4] do
    checkNativeProofAxioms name
