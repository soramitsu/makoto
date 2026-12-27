import HostLiveInputs
import DataBytes

/-! Common reader for the released host statement checks. -/
namespace Makoto.S1.HostLive.Samples
open Schema Raw Full
set_option autoImplicit false
set_option maxRecDepth 8192

def failCase {α : Type} (s : String) : IO α := throw (IO.userError s)

def program (path : String) : IO Schema.Program := do
  let bytes := (← IO.FS.readBinFile path).data.toList
  let some tree := Raw.jsonAt (bytes.length+1) bytes | failCase "Core JSON"
  unless Windows.CoreBytes.encode (bytes.length+1) tree == some (Raw.packQuick bytes) do
    failCase "noncanonical Core"
  let some p := Schema.decode tree | failCase "Core"
  return p

mutual
def gather : List Stmt → List Stmt
  | [] => []
  | x::xs => x :: (nested x ++ gather xs)
def nested : Stmt → List Stmt
  | ⟨.If _ yes no,_,_⟩ => gather yes ++ gather no
  | ⟨.While head _ _ _ body _,_,_⟩ => gather head ++ gather body
  | ⟨.Switch _ arms,_,_⟩ => branches arms
  | _ => []
def branches : List SwitchArm → List Stmt
  | [] => []
  | ⟨_,body⟩::ts => gather body ++ branches ts
end

end Makoto.S1.HostLive.Samples
