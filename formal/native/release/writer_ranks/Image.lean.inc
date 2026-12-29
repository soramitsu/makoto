import Acyclic
namespace Norito.Release.@0@
open Norito.Release.Bounds Norito.Release.Acyclic Norito.Native.Flow
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def imageEnv : Env := ⟨#[@1@],#[],#[],#[]⟩
def imageTable : Table := @2@
def entries : List (Nat × Nat) := [@3@]
def sites : List (Nat × Nat × Nat) := [@4@]
def lookupLimit (p d : Nat) := (sites.find? (fun (k,q,_) => k == p && q == d)).map (fun row => row.2.2)
def linked := fun p => decodeOp imageEnv lookupLimit p (lookup imageTable p)
def utf := @5@
def utfCap := 1623313478486440542524
theorem ranked : certificate imageEnv lookupLimit imageTable = true := by decide +kernel
theorem costs : entries.all (fun (p,n) => 0 < n && creditAt imageTable p == n) = true := by decide +kernel
def mutatedWord := {(lookup imageTable @6@) with code := 0x@7@}
theorem wrongBulkTarget : ((decodeOp imageEnv lookupLimit @6@ mutatedWord).map (Acyclic.fits (creditAt imageTable) (creditAt imageTable @6@))).getD false = false := by decide +kernel
@8@
end Norito.Release.@0@
