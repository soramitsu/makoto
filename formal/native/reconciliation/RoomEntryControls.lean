import RoomEntry
namespace NiuePay.A64.Room.EntryChecks
open NiuePay.Batch
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
def countOne : Lengths := ⟨1, 1, 1, 1, 1, 1, 1, 1⟩
def room : Totals := ⟨2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13⟩
def full := { room with m := top }
example : enter image countOne room = some (.loop true 0 room) := by rfl
example : enter image countOne full = some (.loop false 0 full) := by rfl
example : enter (image.set 48 0xaa1303e8) countOne room =
  some (.loop false 0 room) := by rfl
example : enter (image.set 52 0x540008a9) countOne room = none := by rfl
example : enter (image.set 51 0xf90007f0) countOne room =
  some (.loop true 0 {room with pl := room.cl}) := by rfl
example : enter (image.set 122 0xf90003ed) countOne full =
  some (.loop false 0 {full with ql := full.sh}) := by rfl
example : enter (image.set 129 0xaa0f03ec) countOne full =
  some (.loop false 0 {full with sl := full.ch}) := by rfl
example : enter (image.set 68 0x38696a9e) countOne room = none := by rfl
example : enter (image.set 130 0x38686abe) countOne full = none := by rfl
end NiuePay.A64.Room.EntryChecks
