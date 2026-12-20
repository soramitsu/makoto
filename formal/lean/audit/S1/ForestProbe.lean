import ForestChecks
import ChainProbe

/-! Probe a reached call with the successful option. The overflow rows
are used before assuming word bounds on either computed endpoint.
This prevents a vacuous range or precondition proof on an overflow. -/
namespace Makoto.S1.Forest
open Projection
open Cross (Vars Facts test someTest add asNum required)
open Multi (Cell Fills fills_cons fills_append zeros scalar)
open Chain (pick)

variable {ρ : Env} {ns : List Nat} {g : Call} {s : Cursor} {i r t u j k n : Nat}
  {a : Arg} {hs : Facts} {vs : Vars}

def Zero (ρ : Env) (ns : List Nat) (rs : Nat → Nat) :=
  ∀ j, j < ns.length → ρ.lists (rs j) = zeros (size ns j)

theorem Zero.lengths (h : Zero ρ ns s.root) : Lengths ρ ns s.root := by
  intro j lt
  rw [h j lt,zeros,List.length_replicate]

def Arg.probe (a : Arg) (k : Nat) : List Cell :=
  [scalar (k+a.lo),scalar (k+a.hi),scalar (k+a.lo),scalar (k+a.hi)]

theorem Arg.realize (good : Valid (a.rows i r u t j vs hs))
    (pre : Holds ρ hs) (idx : ρ.ints i = ↑k)
    (lay : Fills ρ u (a.probe k)) : Holds ρ (a.facts i r u) := by
  simp only [Arg.probe,fills_cons,Multi.Cell.read,scalar,Int.natCast_add] at lay
  obtain ⟨⟨x,_⟩,⟨y,_⟩,⟨z,_⟩,⟨w,_⟩,_⟩ := lay
  simp only [Arg.rows,valid_cons,valid_nil,and_true] at good
  obtain ⟨first,second,order,bound⟩ := good
  have lo := (word_iff _ _ (add i a.lo)).mp (first ρ pre)
  simp only [add,E.eval,idx] at lo
  have left : Holds ρ (asNum u (add i a.lo)) := by
    rw [Cross.asNum_iff,x]
    exact ⟨by simp [add,E.eval,idx],lo⟩
  have prefix₁ := holds_append.mpr ⟨pre,left⟩
  have hi := (word_iff _ _ (add i a.hi)).mp (second ρ prefix₁)
  simp only [add,E.eval,idx] at hi
  have right : Holds ρ (asNum (u+1) (add i a.hi)) := by
    rw [Cross.asNum_iff,y]
    exact ⟨by simp [add,E.eval,idx],hi⟩
  have prefix₂ := holds_append.mpr ⟨prefix₁,right⟩
  have le : ρ.ints u ≤ ρ.ints (u+1) := order ρ prefix₂
  have endOk : ρ.ints (u+1) ≤ (ρ.lists r).length := bound ρ prefix₂
  rw [arg_iff]
  rw [idx,x,y,show ρ.ints (u+2) = _ from z,show ρ.ints (u+3) = _ from w]
  rw [x,y] at le
  rw [y] at endOk
  exact ⟨⟨⟨rfl,lo⟩,⟨rfl,hi⟩⟩,⟨rfl,lo⟩,⟨rfl,hi⟩,le,endOk⟩

theorem Arg.necessary (bounds : Holds ρ (a.facts i r u)) (idx : ρ.ints i = ↑k)
    (len : (ρ.lists r).length = size ns a.root)
    (nz : (required r (u+2)).eval ρ 0) : a.Fits ns k := by
  have h := arg_iff.mp bounds
  have lt : ρ.ints (u+2) < ρ.ints (u+3) :=
    (Cross.required_iff h.2.1.2.1 h.2.2.2.2).mp nz
  unfold Fits
  omega

def Call.probe (g : Call) (k : Nat) : List Cell :=
  [scalar 0,scalar 0,scalar 0] ++ g.a.probe k ++ g.b.probe k ++ g.c.probe k

theorem granted (x : ρ.ints (n+1) = 0) (z : ρ.ints (s.base+2) = 0) :
    Holds (pick ρ s.base) (s.grant n) := by
  simp [Cursor.grant,Cursor.alloc,Cross.unpack,holds_cons,holds_nil,
    someTest,word_iff,E.eval,pick,x,z,Word] <;> omega

theorem rows_necessary (ord : g.Bounded ns.length)
    (good : Valid (s.rows ns.length i g vs hs))
    (pre : Holds (pick ρ s.base) hs) (idx : ρ.ints i = ↑k) (x : ρ.ints (ns.length+1) = 0)
    (zero : Zero ρ ns s.root) (lay : Fills ρ s.base (g.probe k)) : g.Fits ns k := by
  simp only [Cursor.rows,ArrayCall.valid_append,valid_cons,valid_nil,and_true] at good
  obtain ⟨⟨⟨first,second⟩,third⟩,na,nb,nc⟩ := good
  simp only [Call.probe,fills_append] at lay
  obtain ⟨⟨⟨prefix₀,a⟩,b⟩,c⟩ := lay
  have z := (fills_cons.mp (fills_cons.mp (fills_cons.mp prefix₀).2).2).1.1
  let τ := pick ρ s.base
  have start := holds_append.mpr ⟨pre,granted (s := s) x z⟩
  have p := Arg.realize first start idx a
  have p' := holds_append.mpr ⟨start,p⟩
  have q := Arg.realize second p' idx b
  have r := Arg.realize third (holds_append.mpr ⟨p',q⟩) idx c
  have all := holds_append.mpr ⟨start,holds_append.mpr ⟨holds_append.mpr ⟨p,q⟩,r⟩⟩
  have lens := zero.lengths
  exact ⟨Arg.necessary p idx (lens _ ord.1.1) (na τ all),
    Arg.necessary q idx (lens _ ord.2.1.1) (nb τ all),
    Arg.necessary r idx (lens _ ord.2.2.1.1) (nc τ all)⟩

end Makoto.S1.Forest
