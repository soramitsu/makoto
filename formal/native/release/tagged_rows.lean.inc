import Lean
namespace Norito.Release.TaggedRows
def readers : Array Nat := #READ_ROWS
def writers : Array Nat := #WRITE_ROWS

def readRow (valid opt : Bool) (t : Fin 3) (pref fits : Bool) : Nat :=
  readers[((((valid.toNat*2+opt.toNat)*3+t.val)*2+pref.toNat)*2+fits.toNat)]!
def writeRow (room absent empty ok : Bool) : Nat :=
  writers[(((room.toNat*2+absent.toNat)*2+empty.toNat)*2+ok.toNat)]!
def byteClass (t : Nat) : Fin 3 := ⟨min 2 t,by omega⟩

theorem readChecked : ∀ (valid opt : Bool) (t : Fin 3) (pref fits : Bool),
    let empty := valid && opt && t.val==0
    let call := valid && t.val<2 && !empty
    readRow valid opt t pref fits =
      ((if empty then 1 else if call && pref && fits then 2 else 0) + 4*call.toNat + 8*valid.toNat) := by decide +kernel

theorem writeChecked : ∀ (room absent empty ok : Bool),
    let call := room && !absent
    let single := room && absent && empty
    let full := call && ok
    writeRow room absent empty ok =
      ((if single then 1 else if full then 2 else 0) + 4*call.toNat + 8*(single || full).toNat) := by decide +kernel

end Norito.Release.TaggedRows
