import Acyclic
namespace Norito.Release.Acyclic
open Norito.Release.Bounds Norito.Native.Flow
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def imageEnv : Env := ⟨#[@0@],#[],#[],#[]⟩
def imageTable : Table := @1@
def siteLimits : List (Nat × Nat × Nat) := [@2@]
def lookupLimit (pc dst : Nat) := (siteLimits.find? (fun (p,q,_) => p == pc && q == dst)).map (fun (_,_,n) => n)
theorem ranked : certificate imageEnv lookupLimit imageTable = true := by decide +kernel
def entryBounds : List (Nat × Nat) := [@3@]
theorem entryCosts : entryBounds.all (fun (p,n) => 0 < n && creditAt imageTable p == n) = true := by decide +kernel
def extraUtfSites : List Nat := [@4@]
def linked := fun p => decodeOp imageEnv lookupLimit p (lookup imageTable p)
def mutationPasses (p word budget : Nat) := let orig := lookup imageTable p; ((decodeOp imageEnv lookupLimit p {orig with code := word}).map (Acyclic.fits (creditAt imageTable) budget)).getD false
theorem changedTail : mutationPasses @5@ 0x@6@ (creditAt imageTable @5@) = false := by decide +kernel
theorem shortBudget : mutationPasses @5@ 0x@7@ 142 = false := by decide +kernel
theorem selfLoop : mutationPasses @8@ 0x14000000 (creditAt imageTable @8@) = false := by decide +kernel
end Norito.Release.Acyclic
