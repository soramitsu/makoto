import LoanLengthsAliases

/-! Interpret the exact quantified Ukehi claims on byte payloads.
All sixteen are applied with actual arguments and proofs of their
full antecedents, including field bounds, aliases and prior tests. -/
namespace Makoto.S1.Loans.Nested.Borrow.Lengths.SourceValues
open Fixture Sequence MakotoPkg.m_main
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 65536

def int (x : UInt8) : Int := x.toNat
def seq (xs : List UInt8) := xs.map int
def cells (x : Row) := [x.a,x.b,x.c,x.d,x.e,x.f]
def row (x : Row) : T_Row := ⟨seq (cells x),int x.flag⟩
def pair (x y : Row) : T_Pair := ⟨row x,row y⟩

def Octet (x : Int) := 0 ≤ x ∧ x ≤ 255

def ValidRow (x : T_Row) :=
  (Makoto.Seq.len x.f_bytes = 6 ∧
    ∀ i : Int, 0 ≤ i → i < 6 → Octet (Makoto.Seq.get x.f_bytes i)) ∧ Octet x.f_flag

def ValidPair (x : T_Pair) := ValidRow x.f_left ∧ ValidRow x.f_right

def ValidSlice (x : List Int) :=
  0 ≤ Makoto.Seq.len x ∧ Makoto.Seq.len x ≤ 18446744073709551615 ∧
    ∀ i : Int, 0 ≤ i → i < Makoto.Seq.len x → Octet (Makoto.Seq.get x i)

def Small (x : List UInt8) := x.length ≤ 18446744073709551615

theorem inByte (x : UInt8) : Octet (int x) := by
  have h := x.toNat_lt
  unfold Octet int
  omega

theorem member {α : Type} [Inhabited α] {xs : List α} {i : Int}
    (lo : 0 ≤ i) (hi : i < Makoto.Seq.len xs) : Makoto.Seq.get xs i ∈ xs := by
  unfold Makoto.Seq.len at hi
  have ok : i.toNat < xs.length := by omega
  rw [Makoto.Seq.get,if_pos lo,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem ok]
  exact List.getElem_mem ok

theorem array (xs : List UInt8) (i : Int) (lo : 0 ≤ i)
    (hi : i < Makoto.Seq.len (seq xs)) : Octet (Makoto.Seq.get (seq xs) i) := by
  obtain ⟨v,_,eq⟩ := List.mem_map.mp (member lo hi)
  rw [seq,←eq]
  exact inByte v

theorem rowOK (x : Row) : ValidRow (row x) :=
  ⟨⟨rfl,array (cells x)⟩,inByte x.flag⟩

theorem pairOK (x y : Row) : ValidPair (pair x y) := ⟨rowOK _,rowOK _⟩

theorem sliceOK {xs : List UInt8} (fits : Small xs) : ValidSlice (seq xs) := by
  refine ⟨Int.natCast_nonneg _,?_,array xs⟩
  unfold Small at fits
  simp [Makoto.Seq.len,seq]
  omega

variable {k : Nat}

/-- The two index-zero obligations apply to all nonempty machine-sized
slice arguments. The size cap is part of the quantified source domains. -/
theorem put (g : Claims.Obligations k) {a d : List UInt8}
    (b c : UInt8) (la : Small a) (ld : Small d) (pa : a ≠ []) (pd : d ≠ []) :
    (0 : Int) < Makoto.Seq.len (seq a) ∧ (0 : Int) < Makoto.Seq.len (seq d) := by
  have va := sliceOK la
  have vd := sliceOK ld
  have ha : (0 : Int) < Makoto.Seq.len (seq a) := by
    simpa [Makoto.Seq.len,seq] using List.length_pos_iff.mpr pa
  have hd : (0 : Int) < Makoto.Seq.len (seq d) := by
    simpa [Makoto.Seq.len,seq] using List.length_pos_iff.mpr pd
  have first := g.1 _ _ _ _ va (inByte b) (inByte c) vd ha hd
  have next := g.2.1 _ _ _ _ 0 va (inByte b) (inByte c) vd ha hd rfl (by decide) first
  exact ⟨first,next⟩

structure Fan (p : T_Pair) (a b c d e : Int) : Prop where
  order1 : a ≤ b
  high1 : b ≤ Makoto.Seq.len p.f_left.f_bytes
  single : c < Makoto.Seq.len p.f_left.f_bytes
  order2 : d ≤ e
  high2 : e ≤ Makoto.Seq.len p.f_right.f_bytes
  disjoint : c < a ∨ b ≤ c
  positive1 : Makoto.Seq.len (Makoto.V2.list_slice p.f_left.f_bytes a b) > 0
  positive2 : Makoto.Seq.len (Makoto.V2.list_slice p.f_right.f_bytes d e) > 0

theorem fan (g : Claims.Obligations k) (x y : Row) : Fan (pair x y) 0 2 2 0 2 := by
  obtain ⟨_,_,g3,g4,g5,g6,g7,g8,g9,g10,_⟩ := g
  have hp := pairOK x y
  have z : (0 : Int) ≤ 0 ∧ (0 : Int) ≤ 18446744073709551615 := by decide
  have m : (0 : Int) ≤ 2 ∧ (2 : Int) ≤ 18446744073709551615 := by decide
  have a := g3 _ hp
  have b := g4 _ hp
  have c := g5 _ 0 2 hp rfl z rfl m a b
  have d := g6 _ 0 2 2 hp rfl z rfl m a b rfl m c
  have e := g7 _ 0 2 2 hp rfl z rfl m a b rfl m c
  exact ⟨a,b,c,d,e,
    g8 _ 0 2 2 0 2 hp rfl z rfl m a b rfl m c rfl z rfl m d e,
    g9 _ 0 2 2 0 2 hp rfl z rfl m a b rfl m c rfl z rfl m d e,
    g10 _ 0 2 2 0 2 hp rfl z rfl m a b rfl m c rfl z rfl m d e⟩

def initial (u v : Row) : Row := {u with a := v.a, c := 8}
def left (u v : Row) : Row := {initial u v with flag := 9}
def right (v : Row) : Row := {v with flag := 9}
def changed (y v : Row) : Row := {right v with a := y.flag}
def final (y u v : Row) : Row := {left u v with a := y.flag}

structure Relay (p q : T_Pair) (n : Nat) : Prop where
  before : 0 < Makoto.Seq.len p.f_right.f_bytes
  write : (n : Int) < Makoto.Seq.len q.f_right.f_bytes
  read : 2 < Makoto.Seq.len q.f_left.f_bytes

theorem relay (g : Claims.Obligations k) (x y u v : Row) :
    Relay (pair (left u v) (right v)) (pair (final y u v) (changed y v)) k := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,g11,g12,g13,_⟩ := g
  have p := pairOK u v
  have other := pairOK x y
  have one := pairOK (initial u v) (right v)
  have two := pairOK (left u v) (right v)
  have three := pairOK (left u v) (changed y v)
  have four := pairOK (final y u v) (changed y v)
  have first := g11 _ _ _ _ _ _ p other one rfl rfl (inByte 9) rfl two
  have zero : (0 : Int) ≤ 0 ∧ (0 : Int) ≤ 18446744073709551615 := by decide
  have write := g12 _ _ _ _ _ _ 0 _ _ _ _ p other one rfl rfl (inByte 9) rfl two rfl zero
    first rfl (inByte y.flag) rfl three four rfl
  have small : (k : Int) < 6 := write
  have valid : 0 ≤ (k : Int) ∧ (k : Int) ≤ 18446744073709551615 := by omega
  have read := g13 _ _ _ _ _ _ 0 _ _ _ _ k p other one rfl rfl (inByte 9) rfl two rfl zero
    first rfl (inByte y.flag) rfl three four rfl rfl valid write
  exact ⟨first,write,read⟩

structure Dispatch (values : List T_Pair) (write read : Int) : Prop where
  destination : write < Makoto.Seq.len values
  source : read < Makoto.Seq.len values
  separated : write ≠ read

theorem dispatch (g : Claims.Obligations k) (x y u v : Row) :
    Dispatch [pair x y,pair u v] 1 0 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,g14,g15,g16⟩ := g
  let values := [pair x y,pair u v]
  have h : Makoto.Seq.len values = 2 ∧
      ∀ i : Int, 0 ≤ i → i < 2 → ValidPair (Makoto.Seq.get values i) := by
    refine ⟨rfl,?_⟩
    intro i lo hi
    have mem := member (xs := values) lo hi
    simp only [values,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with e|e <;> rw [e] <;> exact pairOK _ _
  have write := g14 _ h
  have read := g15 _ 1 h rfl (by decide) write
  exact ⟨write,read,g16 _ 1 0 h rfl (by decide) write rfl (by decide) read⟩

end Makoto.S1.Loans.Nested.Borrow.Lengths.SourceValues
