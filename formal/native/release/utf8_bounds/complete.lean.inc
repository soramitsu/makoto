namespace Norito.Release.Utf8Progress
open Norito.Release.Utf8Scalar
def follows : List Nat → Nat → Bool
  | [],_ => false | [_],_ => true
  | p::q::ps,n => match decodedTable p with
    | none => false | some r => match eval r.op n true 0 with
      | .next t m => t == q && follows (q::ps) m | _ => false
theorem reachesMutation : entry 0 64 64 = some @2@ ∧ follows @0@ 64 = true ∧
    ((List.replicate 16 (255 : Nat)).foldl max 0 &&& 128) ≠ 0 := by decide +kernel
theorem sameScalarWords : raw.extract 136 (136+132) = Utf8Scalar.code := by decide +kernel
def nativeCost (pc : Nat) := if (raw[(pc-@3@)/4]?.getD 0) &&& 0xffc003ff = 0xf100005f then 2 else 1
theorem validatorTerminates (first last size : Nat) (fits : first<2^64 ∧ last<2^64 ∧ size<2^64)
    (choices : Nat → Nat → Bool) (clobbers : Nat → BitVec 64) (bytes : Nat → Bool) :
    ∃ pc steps ret, entry first last size = some pc ∧
      Run decodedTable nativeCost 84 choices clobbers bytes pc (entryCount first last size) steps ret ∧
      19+steps ≤ @4@*(last-first)+@5@ := by
  obtain ⟨pc,started,h⟩ := vectorOrScalarExit first last size fits
  have tail : ∀ n, 0<n → n<16 → ∀ select, ∃ steps ret, Utf8Scalar.Runs Utf8Scalar.code select (Utf8Scalar.pack 84 n 0 0) steps ret ∧ steps ≤ @6@ := by
    intro n lo hi select
    obtain ⟨dt,e,done,_,_,max,_⟩ := scalarTerminates n lo (by omega) select
    exact ⟨dt,e,done,max⟩
  have cost : ∀ pc, nativeCost pc ≤ 2 := by intro pc; unfold nativeCost; split <;> decide
  obtain ⟨dt,e,done,max⟩ := join cost tail choices clobbers bytes h
  exact ⟨pc,dt,e,started,done,by omega⟩
def payloadWords : List Nat := @1@
def wrapperTarget (pc : Nat) (w : List Nat) : Option Nat := do
  let [sp,fp,setup,load,copy,arg,bl,restore,free,ret] := w | none
  guard ([sp,fp,setup,load,copy,arg,restore,free,ret] == [0xd10083ff,0xa9017bfd,0x910043fd,0x3dc00000,0x3d8003e0,0x910003e0,0xa9417bfd,0x910083ff,0xd65f03c0])
  guard (bl >>> 26 == 37)
  Norito.Native.Flow.target (pc+24) (bl%2^26) 26
theorem payloadCallsValidator : wrapperTarget @7@ payloadWords = some @3@ := by decide +kernel
theorem payloadTerminates (first last size : Nat) (fits : first<2^64 ∧ last<2^64 ∧ size<2^64)
    (choices : Nat → Nat → Bool) (clobbers : Nat → BitVec 64) (bytes : Nat → Bool) :
    wrapperTarget @7@ payloadWords = some @3@ ∧
    ∃ pc steps ret, entry first last size = some pc ∧
      Run decodedTable nativeCost 84 choices clobbers bytes pc (entryCount first last size) steps ret ∧
      10+19+steps ≤ @4@*(last-first)+@8@ := by
  obtain ⟨pc,dt,e,started,done,max⟩ := validatorTerminates first last size fits choices clobbers bytes
  exact ⟨payloadCallsValidator,pc,dt,e,started,done,by omega⟩
end Norito.Release.Utf8Progress
#print axioms Norito.Release.Utf8Progress.validatorTerminates
#print axioms Norito.Release.Utf8Progress.payloadTerminates
