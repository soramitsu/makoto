import Makoto.Prelude
import Makoto.Proof.Termination

namespace MakotoPkg
noncomputable section

structure m_geo.T_Point where
  f_x : Int
  f_y : Int
deriving DecidableEq
instance : Inhabited MakotoPkg.m_geo.T_Point :=
  ⟨({ f_x := (0 : Int), f_y := (0 : Int) } : MakotoPkg.m_geo.T_Point)⟩

inductive m_geo.T_Colour where
  | v_Red | v_Green | v_Blue
deriving DecidableEq
instance : Inhabited MakotoPkg.m_geo.T_Colour := ⟨MakotoPkg.m_geo.T_Colour.v_Red⟩

def m_geo.sf_origin (x0_unused : MakotoPkg.m_geo.T_Colour) : MakotoPkg.m_geo.T_Point :=
  ({ f_x := (0 : Int), f_y := (0 : Int) } : MakotoPkg.m_geo.T_Point)

def m_search.sf_sorted (x0_a : List Int) : Prop :=
  ∀ b0_i : Int, ∀ b1_j : Int, (((0 : Int) ≤ b0_i) ∧ ((b0_i ≤ b1_j) ∧ (b1_j < (Makoto.Seq.len x0_a)))) → ((Makoto.Seq.get x0_a b0_i) ≤ (Makoto.Seq.get x0_a b1_j))

def m_math.sf_count (x0_n : Int) : Int :=
  if g0 : (0 : Int) ≤ x0_n then (if c1 : x0_n = (0 : Int) then (0 : Int) else (let b0_prev : Int := x0_n - (1 : Int); (1 : Int) + (MakotoPkg.m_math.sf_count b0_prev))) else (0 : Int)
termination_by (x0_n + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_ledger.sf_sum (x0_s : List Int) : Int :=
  @dite Int (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_s)) → (((0 : Int) ≤ (Makoto.Seq.get x0_s w0)) ∧ ((Makoto.Seq.get x0_s w0) ≤ (18446744073709551615 : Int))))) (Classical.propDecidable _) (fun g0 => if c1 : (Makoto.Seq.len x0_s) = (0 : Int) then (0 : Int) else ((MakotoPkg.m_ledger.sf_sum (Makoto.Seq.subrange x0_s (0 : Int) ((Makoto.Seq.len x0_s) - (1 : Int)))) + (Makoto.Seq.get x0_s ((Makoto.Seq.len x0_s) - (1 : Int))))) (fun g0 => (0 : Int))
termination_by ((Makoto.Seq.len x0_s) + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_rank.sf_factorial (x0_n : Int) : Int :=
  if g0 : (0 : Int) ≤ x0_n then (if c1 : (0 : Int) < x0_n then (x0_n * (MakotoPkg.m_rank.sf_factorial (x0_n - (1 : Int)))) else (1 : Int)) else (0 : Int)
termination_by (x0_n + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_rank.sf_countdown (x0_i : Int) (x0_j : Int) : Int :=
  if g0 : ((0 : Int) ≤ x0_i) ∧ ((0 : Int) ≤ x0_j) then (if c1 : (0 : Int) < x0_j then (MakotoPkg.m_rank.sf_countdown (x0_i + (0 : Int)) (x0_j - (1 : Int))) else (if c2 : (0 : Int) < x0_i then (MakotoPkg.m_rank.sf_countdown (x0_i - (1 : Int)) (3 : Int)) else (1 : Int))) else (0 : Int)
termination_by ((x0_i + (1 : Int)).toNat, (x0_j + (1 : Int)).toNat)
decreasing_by makoto_decreasing

def m_geo.sf_colour (x0_c : MakotoPkg.m_geo.T_Colour) : Int :=
  match x0_c with | MakotoPkg.m_geo.T_Colour.v_Blue => (1 : Int) | _ => (0 : Int)

def m_math.sf_has_payload (x0_o : Option Int) : Int :=
  match x0_o with | some _ => (1 : Int) | none => (0 : Int)

def m_math.sf_bool_match (x0_b : Bool) : Int :=
  if x0_b = false then (3 : Int) else (7 : Int)

def m_search.sf_sorted_code (x0_a : List Int) : Int :=
  @ite Int (MakotoPkg.m_search.sf_sorted x0_a) (Classical.propDecidable _) (1 : Int) (0 : Int)

def m_math.sf_match_count (x0_n : Int) : Int :=
  if g0 : (0 : Int) ≤ x0_n then (let m0 : Int := x0_n; if c1 : m0 = (0 : Int) then (0 : Int) else ((1 : Int) + (MakotoPkg.m_math.sf_match_count (x0_n - (1 : Int))))) else (0 : Int)
termination_by (x0_n + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_math.sf_and (x0_n : Int) : Prop :=
  if g0 : True then (if c1 : (0 : Int) < x0_n then (MakotoPkg.m_math.sf_and (x0_n - (1 : Int))) else False) else False
termination_by (x0_n + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_math.sf_or (x0_n : Int) : Prop :=
  if g0 : True then (if c1 : x0_n ≤ (0 : Int) then True else (MakotoPkg.m_math.sf_or (x0_n - (1 : Int)))) else False
termination_by (x0_n + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_math.sf_implies (x0_n : Int) : Prop :=
  if g0 : True then (if c1 : (0 : Int) < x0_n then (MakotoPkg.m_math.sf_implies (x0_n - (1 : Int))) else True) else False
termination_by (x0_n + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_math.sf_exists (x0_n : Int) : Prop :=
  if g0 : True then (let m0 : Int := (0 : Int); let m1 : Int := x0_n; ∃ b0_i : Int, if c1 : (m0 ≤ b0_i) ∧ (b0_i < m1) then (MakotoPkg.m_math.sf_exists b0_i) else False) else False
termination_by (x0_n + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_math.sf_forall (x0_n : Int) : Prop :=
  if g0 : True then (let m0 : Int := (0 : Int); let m1 : Int := x0_n; ∀ b0_i : Int, if c1 : (m0 ≤ b0_i) ∧ (b0_i < m1) then (MakotoPkg.m_math.sf_forall b0_i) else True) else False
termination_by (x0_n + (1 : Int)).toNat
decreasing_by makoto_decreasing

end
end MakotoPkg
