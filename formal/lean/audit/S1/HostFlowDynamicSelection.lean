import HostFlowDynamicRegular

/-! Measure the dynamic rule on the original Core body inventory.
    Discover candidate slots with permissive call targets, then require
    the actual selection to be closed under every checked call. -/
namespace Makoto.S1.HostLive.StaticFlow.Dynamic
open Schema Raw Full Raw.Full.Goal Machine.VC
open CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def slotsOf (p : Schema.Program) := (ServiceRows.bodies p).map Prod.snd

def candidates (p : Schema.Program) : List Nat :=
  let ids := slotsOf p
  ids.filter fun i => p.fns[i]?.any fun f => StaticFlow.accepts p f ids.contains

def inspect (bs : List UInt8) (whole : Bool) :
    Option (Schema.Program × List Nat) := do
  let p ← GateRaw.Release.decode bs
  let slots := candidates p
  guard (selection p slots && HostReserve.Bridge.declarations p &&
    (!whole || slots == slotsOf p))
  return (p,slots)

variable {p : Schema.Program} {slots : List Nat} {bs : List UInt8} {full : Bool}

theorem bodyIndex {i : Nat} {f : Func} {code : Block}
    (idx : p.fns[i]? = some f) (body : f.body = some code) : i ∈ slotsOf p := by
  refine List.mem_map.mpr ⟨(f,i),?_,rfl⟩
  exact List.mem_filter.mpr ⟨List.mem_zipIdx_iff_getElem?.mpr idx,by simp [body]⟩

theorem inspected (ok : inspect bs full = some (p,slots)) :
    Raw.decodeAll bs = some p ∧ slots = candidates p ∧ selection p slots = true ∧
    HostReserve.Bridge.declarations p = true ∧
    (full = true → ∀ i f code, p.fns[i]? = some f → f.body = some code → i ∈ slots) := by
  simp only [inspect,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,Prod.mk.injEq,Calls.guarded,Bool.and_eq_true,Bool.or_eq_true] at ok
  obtain ⟨prog,read,_,⟨⟨closed,decl⟩,whole⟩,rfl,rfl⟩ := ok
  refine ⟨?_,rfl,closed,decl,?_⟩
  · simpa only [GateRaw.Release.decode,Raw.decodeAll,Raw.decodeAt,Raw.packQuickEq] using read
  rintro rfl i f code idx body
  have eq : candidates prog = slotsOf prog := by simpa using whole
  rw [eq]
  exact bodyIndex idx body

variable [Meaning]

theorem entry (ok : inspect bs full = some (p,slots)) :
    (∀ q, Represents bs q ↔ q = p) ∧
    (Goals slots p source ↔ Selected slots p source) ∧ (Uniform slots p ↔ Execution slots p) := by
  obtain ⟨read,_,checked,_⟩ := inspected ok
  exact ⟨uniqueAt read,selected checked,executionIff checked⟩

theorem allBodies (ok : inspect bs true = some (p,slots)) (duties : Uniform slots p) :
    whole satisfies p source ∧ ∀ next drivers, Coverage.Correct bs p next drivers := by
  obtain ⟨read,_,checked,decl,covers⟩ := inspected ok
  obtain ⟨_,host,rest⟩ := program read checked (covers rfl) decl duties
  exact ⟨host,fun next drivers => ((rest next).2.2 drivers).2⟩

#print axioms bodyIndex
#print axioms inspected
#print axioms entry
#print axioms allBodies
end Makoto.S1.HostLive.StaticFlow.Dynamic
