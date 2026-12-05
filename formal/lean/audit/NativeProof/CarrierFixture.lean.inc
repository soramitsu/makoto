
namespace CheckedFixture
open NativeProof.CarrierDefaults NativeProof.CarrierDeclarations
open MakotoPkg.m_sample

def sourceTypes : List Declaration := [
  .enumeration 0 "sample::Phase" ["Zulu","Alpha","Middle"],
  .refinement 1 (.machineInt 64),
  .record 2 "sample::Inner" [("f_word",.named 1),("f_flag",.boolean),("f_phase",.named 0),
    ("f_bytes",.array (.machineInt 8) 7)],
  .record 3 "sample::Nested" [("f_right",.named 2),("f_left",.named 2)],
  .record 4 "sample::Empty" []]

def phase : Shape := .enumeration "sample::Phase" ["Zulu","Alpha","Middle"]
def inner : Shape := .record "sample::Inner" (.cons "f_word" (.refined (.machineInt 64))
  (.cons "f_flag" .boolean (.cons "f_phase" phase (.cons "f_bytes" (.array (.machineInt 8) 7) .nil))))
def nested : Shape := .record "sample::Nested" (.cons "f_right" inner (.cons "f_left" inner .nil))

theorem resolved : (qualified sourceTypes (.named 3)).map Subtype.val = some nested := rfl

def encodePhase : T_Phase → Value phase
  | .v_Zulu => (0 : Fin 3) | .v_Alpha => (1 : Fin 3) | .v_Middle => (2 : Fin 3)

def encodeInner (x : T_Inner) : Value inner := (x.f_word,x.f_flag,encodePhase x.f_phase,x.f_bytes,())
def encodeNested (x : T_Nested) : Value nested := (encodeInner x.f_right,encodeInner x.f_left,())

theorem compatible : encodeNested (default : T_Nested) =
    (instanceOf nested (by simp [nested,inner,phase,valid,validFields])).default := rfl

theorem evaluated {v n} (accepted : ground nested depth room = some (v,n)) :
    v = encodeNested (default : T_Nested) := by
  rw [compatible]
  exact (ground_default _ _ v accepted).symm

end CheckedFixture

run_cmd
  for name in [`CheckedFixture.resolved, `CheckedFixture.compatible, `CheckedFixture.evaluated,
      `firstVariant, `nestedProjection, `optionAbsent] do
    checkNativeProofAxioms name
