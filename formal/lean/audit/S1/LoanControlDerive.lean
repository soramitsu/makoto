import LoanControlVC
import LoanControlCount

namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured
open Fixture (Row)
open CoreVC.Native.Example.CheckedMixed
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 9000000

def locals : Layout :=
  ⟨[.Int .U8,.Array (.Struct 1) 2,.Int .U8,.Int .U16,.Bool,.Int .U8,.Int .U16],.Int .U16⟩

theorem actual_types : layout merged 9 = some locals := by core_refl

def input (n : Nat) (x y u v : Row) (s : Frame) := s = argument n (rows x y u v)

/-- Solve the typed VCs directly. The proof only supplies slot equations,
input rows, a loop invariant and arithmetic facts. -/
theorem derive {n : Nat} (fit : n ≤ 255) (x y u v : Row) :
    Valid merged 9 7 (input n x y u v) (contract n (written x y u v)) := by
  refine ⟨locals,count,actual_types,actual,?_⟩
  rintro _ rfl
  refine ⟨.num .u8 n,rfl,⟨.Int .U8,rfl,rfl,by omega,by omega⟩,
    ⟨by decide,.Int .U8,rfl,rfl,by omega,by omega⟩,
    ⟨by decide,.Int .U16,rfl,rfl,by decide,by decide⟩,?_⟩
  refine ⟨fun k t => ∃ i, Loop.Inv n (written x y u v) i k t,
    ⟨n,0,fit,Nat.zero_add _,rfl,x,y,u,v,⟨rfl,rfl,rfl⟩,rfl⟩,?_⟩
  rintro k t ⟨i,_,total,arg,a,b,c,d,live,writtenEq⟩
  refine ⟨k,live.2.1,⟨.Int .U8,rfl,rfl,by omega,by omega⟩,
    ⟨by decide,.Bool,rfl,rfl⟩,decide (0 < (k : Int)),⟨rfl,rfl⟩,?_⟩
  cases k with
  | zero =>
    have eq : i = n := by omega
    subst i
    refine ⟨a,b,c,d,⟨rfl,live.1⟩,.num .u16 n,live.2.2,rfl,
      ⟨rfl,by omega,by omega⟩,rfl,?_,arg,live.2.1,live.2.2,rfl⟩
    exact congrArg some writtenEq
  | succ k =>
    have yes : decide (0 < ((k+1 : Nat) : Int)) = true := by simp
    rw [yes]
    refine ⟨(k+1 : Nat),live.2.1,⟨.Int .U8,rfl,rfl,by omega,by omega⟩,by omega,by omega,
      ⟨by decide,.Int .U8,rfl,rfl,by omega,by omega⟩,a,b,c,d,⟨rfl,live.1⟩,?_⟩
    refine ⟨.num .u8 (((k+1 : Nat) : Int)-1),rfl,⟨.Int .U8,rfl,rfl,by omega,by omega⟩,
      ⟨by decide,.Int .U8,rfl,rfl,by omega,by omega⟩,?_⟩
    refine ⟨i,live.2.2,⟨.Int .U16,rfl,rfl,by omega,by omega⟩,by omega,by omega,
      ⟨by decide,.Int .U16,rfl,rfl,by omega,by omega⟩,?_⟩
    refine ⟨.num .u16 ((i : Int)+1),rfl,⟨.Int .U16,rfl,rfl,by omega,by omega⟩,
      ⟨by decide,.Int .U16,rfl,rfl,by omega,by omega⟩,?_⟩
    refine ⟨k,by omega,i+1,fit,by omega,arg,a,b,Dispatch.postLeft b c,
      Dispatch.postRight b d,⟨rfl,?_,rfl⟩,writtenEq⟩
    exact congrArg (fun m => some (Value.num .u8 m)) (by omega)

theorem typed {p : Schema.Program} (bytes : Windows.CoreBytes.Projected raw Schema.decode p)
    {n : Nat} (fit : n ≤ 255) (x y u v : Row) (o : Nat → Choice) :
    ∃ code r t i, decode p 9 7 = some code ∧ contract n (written x y u v) r t ∧
      (∃ bound, ∀ f, bound ≤ f → run p 9 7 o (argument n (rows x y u v)) f = some ⟨.ret r,t,i⟩) ∧
      ∀ z, Control.Path (Control.tick (model p) o) (.enter code [] (argument n (rows x y u v)) 0) z →
        Control.Path (Control.tick (model p) o) z (.unwind ⟨.ret r,t,i⟩ []) := by
  cases projected.unique bytes
  obtain ⟨c,r,t,i,decoded,post,_,fuel,path⟩ :=
    safe (s := argument n (rows x y u v)) linked (derive fit x y u v) rfl o
  exact ⟨c,r,t,i,decoded,post,fuel,fun z reached => (path z reached).1⟩

#print axioms actual_types
#print axioms derive
#print axioms typed
end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured
