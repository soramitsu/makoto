import HostTypedSearchPivot
import HostTypedSearchFit

/-! Emit unit-row divisions before the final weighted sum. References
    name positions in the current ordered row vector. Projected rows
    are search state only. The verifier recomputes them from scratch. -/
namespace Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Symbolic.Guarded.Search
open Schema
set_option autoImplicit false
set_option maxHeartbeats 9600000
set_option maxRecDepth 8192

def encode : List Piece → List Int → Weighted.Steps × List Int
  | [],ws => ([],ws)
  | e::es,ws =>
    if e.divisor = 1 then
      encode es (ws.set e.index (ws[e.index]?.getD 0 + e.scale))
    else
      let (ds,all) := encode es (ws ++ [e.scale])
      (⟨(origin ws.length).set e.index 1,e.divisor⟩::ds,all)

def emit (k : Nat) (es : List Piece) : Weighted.Steps :=
  let (divisions,ws) := encode es (origin k)
  match es with
  | [] => []
  | [e] => if e.scale = 1 then divisions else divisions ++ [⟨ws,1⟩]
  | _ => divisions ++ [⟨ws,1⟩]

def project : Rows → Weighted.Steps → Rows
  | rs,[] => rs
  | rs,c::cs => project (rs ++ [Weighted.divide (Form.combination c.weights rs) c.divisor]) cs

def plan (limit : Nat) (rs : Rows) (q : Form) : Weighted.Steps :=
  if enough rs q then []
  else ((decompose rs limit limit q).map (emit rs.length)).getD []

def build (limit : Nat) : Rows → Rows → Weighted.Steps
  | _,[] => []
  | rs,q::qs =>
    let ds := plan limit rs q
    ds ++ build limit (project rs ds) qs

def widths : Nat → Weighted.Steps → Nat → Prop
  | k,[],n => k = n
  | k,c::tail,n => c.weights.length = k ∧ widths (k+1) tail n

theorem encoding (es : List Piece) (ws : List Int) :
    (encode es ws).1.length ≤ es.length ∧
    widths ws.length (encode es ws).1 (encode es ws).2.length := by
  induction es generalizing ws with
  | nil => exact ⟨Nat.le_refl _,rfl⟩
  | cons e es ih =>
    rw [encode]
    split
    · obtain ⟨size,ok⟩ := ih (ws.set e.index (ws[e.index]?.getD 0 + e.scale))
      rw [List.length_set] at ok
      exact ⟨Nat.le_succ_of_le size,ok⟩
    have ⟨size,ok⟩ := ih (ws ++ [e.scale])
    rw [List.length_append,List.length_singleton] at ok
    exact ⟨Nat.succ_le_succ size,by simp only [widths,origin,List.length_set,List.length_replicate];exact ⟨trivial,ok⟩⟩

theorem bound (es : List Piece) (k : Nat) :
    (emit k es).length ≤ es.length + 1 := by
  have len := (encoding es (origin k)).1
  unfold emit
  dsimp only
  split <;> simp only [List.length_append,List.length_singleton,List.length_nil] at *
  · omega
  · split
    · omega
    rw [List.length_append,List.length_singleton]
    omega
  omega

theorem cost (limit : Nat) (rs qs : Rows) :
    (build limit rs qs).length ≤ qs.length * (limit+1) := by
  induction qs generalizing rs with
  | nil => simp [build]
  | cons q qs ih =>
    have len : (plan limit rs q).length ≤ limit + 1 := by
      unfold plan
      split
      · exact Nat.zero_le _
      cases hit : decompose rs limit limit q with
      | none => exact Nat.zero_le _
      | some es => exact Nat.le_trans (bound es _) (Nat.succ_le_succ (found hit).1)
    rw [build,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm (qs.length * _)]
    exact Nat.add_le_add len (ih _)

#print axioms encoding
#print axioms bound
#print axioms cost
end Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Symbolic.Guarded.Search
