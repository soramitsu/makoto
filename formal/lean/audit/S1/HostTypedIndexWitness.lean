import HostTypedIndexPath
import HostTypedIndexUpper
import HostTypedIndexInfer

/-! Lifting local constraints to actual reads, with fresh ranges and
    exact option payloads. Never carry a fact about an old binder into
    the scope of a new binder. -/
namespace Makoto.S1.Raw.Full.Goal.WindowsMeaning.Specifications.Bounds
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

variable {q : Quantities} {g h : List Fact} {s t u : Expr} {k : Int} {i : Nat}
variable {p : Schema.Program} {r : Table} {m : Meaning} {f : Func} {v : View}
    {e a b : Spec} {z : Binder} {σ : Names} {post : Bool} {j : Nat}

def Persistent (q : Quantities) (g : List Fact) :=
  ∀ slots, Valid {q with slot := slots} g

theorem current (ok : Persistent q g) : Valid q g := ok q.slot

theorem fresh (ok : Persistent q g) (i : Nat) (n : Int) : Persistent (changed q i n) g := ok

theorem unbound (ok : Context p f post σ q v) : Context p f post emptyNames q v :=
  ⟨ok.localNow,ok.localOld,ok.sizeNow,ok.sizeOld,ok.result,ok.extent,ok.typed,
    fun _ _ h => by contradiction⟩

def access (p : Schema.Program) (r : Table) (f : Func) (post : Bool)
    (σ : Names) (g : List Fact) (a b : Spec) : Bool :=
  match number p r f post σ b,extent p r f post a with
  | some i,some n => within g i n
  | _,_ => false

theorem witnessed {ty : Schema.Ty} {sp : Span} (defs : accepts p r = true)
    (ok : Context p f post σ q v) (facts : Valid q g)
    (hit : access p r f post σ g a b = true) :
    Selected p (interpretation p r) v a b ty sp := by
  unfold access at hit
  split at hit <;> try contradiction
  rename_i index size
  have proof := inside facts hit
  rw [← exactNumber defs ok index,← measured defs ok size] at proof
  exact selected proof.1 proof.2

def interval (i : Nat) (x y : Expr) : List Fact := [.le x (.var i),.lt (.var i) y]

theorem ranged (defs : accepts p r = true) (ok : Context p f post σ q v)
    (lo : number p r f post emptyNames a = some s)
    (hi : number p r f post emptyNames b = some t)
    (low : (@mean (interpretation p r) p v a).num ≤ k)
    (high : k < (@mean (interpretation p r) p v b).num) :
    Valid (changed q i k) (interval i s t) := by
  rw [endpoint defs (unbound ok) lo i k] at low
  rw [endpoint defs (unbound ok) hi i k] at high
  intro d mem
  simp only [interval,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · simpa only [Holds,val,changed,if_true] using low
  simpa only [Holds,val,changed,if_true] using high

theorem unsigned (ok : Data.inRange .Usize k = true) : 0 ≤ k :=
  (of_decide_eq_true (show decide (0 ≤ k ∧ k < (2:Int)^Data.bits .Usize) = true from ok)).1

theorem actualOption (ok : Context p f post σ q v)
    (yes : post = true) (ret : f.ret = .Option (.Int .Usize)) :
    (v.result = .node .none [] ∨ ∃ n, v.result = .node .some [.int n]) ∧
      ∀ n, v.result = .node .some [.int n] →
        Valid (changed q i n) [.le (.lit 0) (.var i)] := by
  have typed := ok.typed yes
  rw [ret] at typed
  rcases optionValue typed with no|⟨k,found,range⟩
  · exact ⟨.inl no,fun _ some => by rw [no] at some; cases some⟩
  refine ⟨.inr ⟨k,found⟩,?_⟩
  intro n some
  rw [found] at some
  have eq : k = n := by simpa [Image.int] using some
  subst n
  apply single
  simpa only [Holds,val,changed,if_true] using unsigned range

#print axioms witnessed
#print axioms ranged
#print axioms actualOption
end Makoto.S1.Raw.Full.Goal.WindowsMeaning.Specifications.Bounds
