import HostByteBound
import HostLeafBound

/-! A single ordinary child bound applies to every eligible shared byte
    argument. It depends on the checked declaration and its input domain,
    independently of the host replies that supply the bytes. -/
namespace Makoto.S1.HostLive.StaticFlow.Sequence
open Schema Raw Full
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable [Goal.Meaning] {p : Schema.Program} {g : Func} {code : Block}
  {rows : List Goal.Obligation}

theorem uniformBytes (decl : Calls.declared p g = true) (params : g.params = [⟨0,.Ref⟩])
    (bytes : ∃ d, g.locals[0]? = some d ∧ d.ty = .Slice (.Int .U8))
    (finite : g.mayDiverge = false) (body : g.body = some code)
    (checked : Static.block p g code (Static.begin g) = some ⟨none,[]⟩)
    (generated : Goal.goals p g = some rows) (valid : ∀ o ∈ rows, o.Valid p) :
    ∃ N, ∀ v, Goal.Suits p g [v] → Goal.Requires p g [v] →
      Bound p g [.block (machine.start code)] (Goal.loaded g [v]) N := by
  obtain ⟨d,slot,ty⟩ := bytes
  obtain ⟨enough,closed,_⟩ := Calls.declaredParts decl
  have plain : ∀ arg ∈ g.params, arg.mode ≠ .RefMut := by simp [params]
  let eligible := fun v => Goal.Suits p g [v] ∧ Goal.Requires p g [v]
  let B := fun v => Bound p g [.block (machine.start code)] (Goal.loaded g [v])
  have point : ∀ v, eligible v → ∃ n, B v n := by
    rintro v ⟨suits,pre⟩
    exact (leafStart (c := ⟨Raw.start machine 0 code,[],0⟩)
      closed enough plain finite body checked generated valid suits pre rfl).bound
  have typed : ∀ v, eligible v → Static.Has p false (.Slice (.Int .U8)) v := by
    intro v ok
    rw [← ty]
    exact ok.1.typed 0 v d rfl slot
  have limited : ∀ v, eligible v → v.children.length ≤ Goal.most p (.Int .U8) :=
    fun v ok => ok.2.1 0 v d (.Int .U8) rfl slot ty
  obtain ⟨n,all⟩ := uniformSlices typed limited (B := B) (fun _ _ _ => Bound.mono) point
  exact ⟨n,fun v suits pre => all v ⟨suits,pre⟩⟩

#print axioms uniformBytes
end Makoto.S1.HostLive.StaticFlow.Sequence
