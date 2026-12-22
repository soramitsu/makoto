import LoanControlNested

/-! Two loops, an early break, a continue targeting the outer loop,
and multiple dispatches. Only the outer back edge requires a decrease. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested
open Fixture (Row)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

theorem inner_rule {q : Goal} {n i k : Nat} {s : Frame} {final : Value}
    (positive : 0 < n) (inv : Loop.Inv n final i k s)
    (leave : ∀ t, Loop.Inv n final i k t → q .normal t)
    (resume : ∀ t, Loop.Inv n final i k t → q (.jump false 0) t) :
    vc fields inner q s := by
  refine ⟨fun _ t => Loop.Inv n final i k t,⟨0,inv⟩,?_⟩
  rintro rank t ⟨fit,total,arg,a,b,c,d,live,done⟩
  refine ⟨n,arg,⟨.Int .U8,rfl,rfl,by omega,by omega⟩,
    ⟨by decide,.Bool,rfl,rfl⟩,decide (0 < (n : Int)),⟨rfl,rfl⟩,?_⟩
  have yes : decide (0 < (n : Int)) = true := by simp [positive]
  rw [yes]
  refine ⟨k,live.2.1,⟨.Int .U8,rfl,rfl,by omega,by omega⟩,
    ⟨by decide,.Bool,rfl,rfl⟩,decide (0 < (k : Int)),⟨rfl,rfl⟩,?_⟩
  split
  · refine ⟨a,b,c,d,⟨rfl,live.1⟩,leave _ ?_⟩
    exact ⟨fit,total,arg,a,b,Dispatch.postLeft b c,Dispatch.postRight b d,
      ⟨rfl,live.2⟩,done⟩
  · exact resume _ ⟨fit,total,arg,a,b,c,d,live,done⟩

theorem nested_valid {n : Nat} (fit : n ≤ 255) (x y u v : Row) :
    Valid program 9 13 (input n x y u v) (contract n (written x y u v)) := by
  refine ⟨fields,body,declared,parsed,?_⟩
  rintro _ rfl
  refine ⟨x,y,u,v,⟨rfl,rfl⟩,.num .u8 n,rfl,⟨.Int .U8,rfl,rfl,by omega,by omega⟩,
    ⟨by decide,.Int .U8,rfl,rfl,by omega,by omega⟩,
    ⟨by decide,.Int .U16,rfl,rfl,by decide,by decide⟩,?_⟩
  refine ⟨fun k t => ∃ i, Loop.Inv n (written x y u v) i k t,
    ⟨n,0,fit,Nat.zero_add _,rfl,x,y,Dispatch.postLeft y u,Dispatch.postRight y v,
      ⟨rfl,rfl,rfl⟩,rfl⟩,?_⟩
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
    refine inner_rule (n := n) (final := written x y u v) (k := k) (i := i+1)
      (by omega) ?_ (fun _ h => ⟨k,by omega,i+1,h⟩) (fun _ h => ⟨k,by omega,i+1,h⟩)
    refine ⟨fit,by omega,arg,a,b,Dispatch.postLeft b c,
      Dispatch.postRight b d,⟨rfl,?_,rfl⟩,writtenEq⟩
    exact congrArg (fun m => some (Value.num .u8 m)) (by omega)

theorem released {p : Schema.Program} (same : Windows.CoreBytes.Projected bytes Schema.decode p)
    {n : Nat} (fit : n ≤ 255) (x y u v : Row) (o : Nat → Choice) :
    Good p 9 13 (argument n (rows x y u v)) (contract n (written x y u v)) o :=
  from_bytes projection linked_services (nested_valid fit x y u v) p same _ rfl o

#print axioms inner_rule
#print axioms nested_valid
#print axioms released
end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested
