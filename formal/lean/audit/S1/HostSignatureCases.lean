import HostSignatures

/-! Controls on the two-slice executable host declaration used by echo. -/
namespace Makoto.S1.HostSignatures.Cases
open Schema
set_option autoImplicit false

private def span : Span := ⟨4294967295,0,0⟩

private def slice (n : String) : LocalDecl := ⟨.Source n 0,.Slice (.Int .U8),false,false,span⟩

private def env : Func := {
  name := ⟨"@builtin","os_env_get"⟩
  isPublic := true
  test := false
  inlineAlways := false
  clearRegisters := false
  contractCases := []
  params := [⟨0,.Ref⟩,⟨1,.RefMut⟩]
  ret := .Int .I64
  locals := [slice "key",slice "output"]
  requires := []
  ensures := []
  traitContract := none
  decreases := []
  effects := [.Env]
  body := none
  intrinsic := some (.Host .EnvGet)
  mayDiverge := false
  span := span
}

theorem accepted : accepts .EnvGet env = true := by cbv
theorem wrongTag : accepts .EnvGet {env with intrinsic := some (.Host .Arg)} = false := by cbv
theorem wrongName : accepts .EnvGet {env with name := ⟨"@builtin","os_arg"⟩} = false := by cbv
theorem duplicateLocal : accepts .EnvGet {env with params := [⟨0,.Ref⟩,⟨0,.RefMut⟩]} = false := by cbv
theorem wrongMode : accepts .EnvGet {env with params := [⟨0,.Ref⟩,⟨1,.Ref⟩]} = false := by cbv
theorem repeatedName : accepts .EnvGet {env with locals := [slice "k",slice "k"]} = false := by cbv
theorem missingSlot : accepts .EnvGet {env with locals := [slice "k"]} = false := by cbv
theorem wrongType : accepts .EnvGet {env with locals := [slice "k",
    {slice "out" with ty := .Slice (.Int .U16)}]} = false := by cbv
theorem wrongResult : accepts .EnvGet {env with ret := .Int .U64} = false := by cbv
theorem extraIo : accepts .EnvGet {env with effects := [.Io]} = false := by cbv
theorem duplicateEffect : accepts .EnvGet {env with effects := [.Env,.Env]} = false := by cbv
theorem executable : accepts .EnvGet {env with body := some []} = false := by cbv

end Makoto.S1.HostSignatures.Cases
