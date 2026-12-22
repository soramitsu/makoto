import BlendLive
import ForestProbe

/-! A reached prefix admits arbitrary assignments to the remaining
declarations. The model keeps the actual inputs and all current bytes.
Pending option binders can be filled independently of earlier choices. -/
namespace Makoto.S1.Blend.Actual
open Projection
open Forest (Roots Cursor Piece size)
open Multi (Cell Fills fills_append fills_cons scalar bit fit)
open Cross (Facts)

def Space (u : Nat) (P : Env → Prop) :=
  ∀ (xs : List Cell) (opt : Nat → Option Int), ∃ ρ, P ρ ∧ Fills ρ u xs ∧
    ∀ j ≥ u, ρ.options j = opt j

variable {u v i k r : Nat} {P Q : Env → Prop} {q : Shape} {ρ : Env}
  {s : Cursor} {a b c : Roots} {ns : List Nat} {hs : Facts} {x : Int}

theorem Space.empty : Space 0 (fun _ => True) := by
  intro xs opt
  exact ⟨{Multi.envOf xs with options := opt},trivial,Multi.full xs,fun _ _ => rfl⟩

theorem Space.map (pre : Space u P) (f : ∀ ρ, P ρ → Q ρ) : Space u Q := by
  intro xs opt
  obtain ⟨τ,ok,rest⟩ := pre xs opt
  exact ⟨τ,f τ ok,rest⟩

theorem Space.fill (pre : Space u P) (ys : List Cell) (len : u + ys.length = v)
    (opt : Option Int := none) : Space v (fun τ => P τ ∧ Fills τ u ys ∧
      ∀ j, u ≤ j → j < v → τ.options j = opt) := by
  intro xs f
  obtain ⟨τ,h,lay,pick⟩ := pre (ys ++ xs) (fun j => if j < v then opt else f j)
  rw [fills_append,len] at lay
  refine ⟨τ,⟨h,lay.1,fun j low hi => ?_⟩,lay.2,fun j hi => ?_⟩
  · rw [pick j low,if_pos hi]
  rw [pick j (by omega),if_neg (by omega)]

theorem Space.pad (pre : Space u P) (le : u ≤ v) : Space v P :=
  (pre.fill (List.replicate (v-u) default) (by simp; omega)).map fun _ h => h.1

def number : Value → Int
  | .scalar (.num .u8 x) => x
  | _ => 0

def data (a : Roots) (r : Nat) := (a r).map number

def Recorded (ρ : Env) (ns : List Nat) (rs : Nat → Nat) (a : Roots) :=
  ∀ j, j < ns.length → ρ.lists (rs j) = data a j

def arrays (a : Roots) (js : List Nat) := js.map fun j => ({bytes := data a j} : Cell)

theorem arrays_at {js : List Nat} (lay : Fills ρ u (arrays a js)) (mem : r ∈ js) :
    ρ.lists (u+js.idxOf r) = data a r := by
  have atR : js[js.idxOf r]? = some r := by
    clear lay
    induction js with
    | nil => contradiction
    | cons j js ih =>
      by_cases e : j = r
      · simp [e]
      simp [List.idxOf_cons,beq_eq_false_iff_ne.mpr e,
        ih ((List.mem_cons.mp mem).resolve_left (Ne.symm e))]
  exact (lay _ {bytes := data a r} (by simp only [arrays,List.getElem?_map,atR]; rfl)).2.2

theorem bytes_ok {xs : List Value} (h : Forest.Bytes xs) : BytesOK (xs.map number) := by
  intro j l hi
  rw [List.length_map] at hi
  have lt : j.toNat < xs.length := by omega
  obtain ⟨w,eq,ok⟩ := h _ (List.getElem_mem lt)
  simp only [Makoto.Seq.get,if_pos l,List.getD_eq_getElem?_getD,List.getElem?_map,
    List.getElem?_eq_getElem lt,eq,Option.map_some,Option.getD_some,Value.num,number]
  exact ok

theorem recorded_array (ok : Legal ns a) (lt : r < ns.length) :
    Projection.Array (size ns r) (data a r) := by
  obtain ⟨_,st⟩ := ok
  exact ⟨(List.length_map ..).trans (st.len _ lt),bytes_ok (st.typed _ lt)⟩

theorem Recorded.lengths (roots : Recorded ρ ns s.root a) (ok : Legal ns a) :
    Forest.Lengths ρ ns s.root := by
  intro j lt
  rw [roots j lt,(recorded_array ok lt).1]

structure Input (q : Shape) where
  first : Nat
  second : Nat
  arg : Int
  factors : Nat → Int
  low : q.low ≤ first
  high : first ≤ q.l
  limit : second ≤ q.m
  small : Ty.u8.Fits arg
  coeff : q.Input factors

structure Fixed (d : Input q) (ρ : Env) : Prop where
  first : ρ.ints q.sizes.length = ↑d.first
  arg : ρ.ints (q.sizes.length+1) = d.arg
  second : ρ.ints (q.sizes.length+2) = ↑d.second
  factors : ∀ f, f < q.factors.length → ρ.ints (q.sizes.length+3+f) = d.factors f

structure Here (d : Input q) (s : Cursor) (i k : Nat) (a : Roots) (ρ : Env) : Prop where
  input : Fixed d ρ
  idx : ρ.ints i = ↑k
  roots : Recorded ρ q.sizes s.root a

def Reach (d : Input q) (s : Cursor) (i k : Nat) (a : Roots) (hs : Facts) :=
  Space s.base fun τ => Holds τ hs ∧ Here d s i k a τ

-- A plan can be laid out again at a different declaration offset.
-- The negative arm needs this when its binders follow the positive arm.
def Plan (d : Input q) (s : Cursor) (i k : Nat) (a b : Roots) (p : Piece) :=
  ∀ P : Env → Prop, Space s.base P → (∀ τ, P τ → Here d s i k a τ) →
    Space p.next.base fun τ => P τ ∧ Holds τ p.facts ∧ Here d p.next i k b τ

variable {d : Input q} {p w : Piece}

theorem Plan.seq (first : Plan d s i k a b p) (last : Plan d p.next i k b c w) :
    Plan d s i k a c (p.seq w) := by
  intro P pre given
  exact (last _ (first P pre given) fun _ h => h.2.2).map fun _ h =>
    ⟨h.1.1,holds_append.mpr ⟨h.1.2.1,h.2.1⟩,h.2.2⟩

theorem Reach.after (pre : Reach d s i k a hs) (plan : Plan d s i k a b p) :
    Reach d p.next i k b (hs ++ p.facts) :=
  (plan _ pre fun _ h => h.2).map fun _ h => ⟨holds_append.mpr ⟨h.1.1,h.2.1⟩,h.2.2⟩

end Makoto.S1.Blend.Actual
