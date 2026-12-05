import Makoto.Proof.Auto
import MakotoPkg.Defs

open MakotoPkg
namespace MakotoUnfoldingTests

theorem factorial_at_four : m_rank.sf_factorial (4 : Int) = (24 : Int) := by
  decide +kernel

theorem factorial_off_domain : m_rank.sf_factorial (-1 : Int) = (0 : Int) := by
  decide +kernel

theorem lexicographic_at_two : m_rank.sf_countdown (2 : Int) (0 : Int) = (1 : Int) := by
  simp [m_rank.sf_countdown]

theorem kept_let (n : Int) (h : 0 < n) :
    m_math.sf_count n = 1 + m_math.sf_count (n - 1) := by
  ukehi_unfold [MakotoPkg.m_math.sf_count]

theorem bound_scrutinee (n : Int) (h : 0 < n) :
    m_math.sf_match_count n = 1 + m_math.sf_match_count (n - 1) := by
  ukehi_auto

theorem and_step (n : Int) (h : 0 < n) :
    m_math.sf_and n ↔ m_math.sf_and (n - 1) := by
  ukehi_auto

theorem or_step (n : Int) (h : 0 < n) :
    m_math.sf_or n ↔ m_math.sf_or (n - 1) := by
  ukehi_unfold [MakotoPkg.m_math.sf_or]

theorem implies_step (n : Int) (h : 0 < n) :
    m_math.sf_implies n ↔ m_math.sf_implies (n - 1) := by
  ukehi_auto

theorem short_circuit_bases (n : Int) (h : n ≤ 0) :
    ¬ m_math.sf_and n ∧ m_math.sf_or n ∧ m_math.sf_implies n := by
  ukehi_auto

theorem exists_empty (n : Int) (h : n ≤ 0) : ¬ m_math.sf_exists n := by
  ukehi_unfold [MakotoPkg.m_math.sf_exists]

theorem forall_empty (n : Int) (h : n ≤ 0) : m_math.sf_forall n := by
  ukehi_unfold [MakotoPkg.m_math.sf_forall]

theorem match_values (i : Int) :
    m_geo.sf_colour m_geo.T_Colour.v_Blue = 1 ∧
    m_geo.sf_colour m_geo.T_Colour.v_Red = 0 ∧
    m_math.sf_has_payload (some i) = 1 ∧ m_math.sf_has_payload none = 0 ∧
    m_math.sf_bool_match true = 7 ∧ m_math.sf_bool_match false = 3 := by
  ukehi_auto

theorem classical_data_branch (a : List Int) (h : m_search.sf_sorted a) :
    m_search.sf_sorted_code a = 1 := by
  ukehi_unfold [MakotoPkg.m_search.sf_sorted_code]

end MakotoUnfoldingTests
