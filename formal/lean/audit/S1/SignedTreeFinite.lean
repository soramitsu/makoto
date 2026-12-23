import SignedTreeValid

/-! Exhaustive decision for small fixtures. The row and execution
theorems quantify over all permitted valuations without enumeration. -/
namespace Makoto.S1.SignedTree
open SignedSlice (Bounds)

variable {α β : Type} [Inhabited α] {q : Shape} {ns ms : Nat → Nat} {h g : Nat → Int}
  {d m : Nat} {xs : List Op}

def front (a : α) (f : Nat → α) : Nat → α
  | 0 => a
  | j+1 => f j

def choices (f : β → List α) : List β → List (Nat → α)
  | [] => [fun _ => default]
  | b::bs => (f b).flatMap fun a => (choices f bs).map (front a)

theorem choice_mem {f : β → List α} {bs : List β} {w : Nat → α} (hit : w ∈ choices f bs) :
    ∀ i (lt : i < bs.length), w i ∈ f bs[i] := by
  induction bs generalizing w with
  | nil => simp
  | cons b bs ih =>
    rw [choices] at hit
    obtain ⟨a,mem,t⟩ := List.mem_flatMap.mp hit
    obtain ⟨v,tail,rfl⟩ := List.mem_map.mp t
    intro i lt
    cases i with
    | zero => exact mem
    | succ i => exact ih tail i (by simpa using lt)

theorem choice_cover {f : β → List α} {bs : List β} {w : Nat → α}
    (mem : ∀ i (lt : i < bs.length), w i ∈ f bs[i]) :
    ∃ u ∈ choices f bs, ∀ i < bs.length, u i = w i := by
  induction bs generalizing w with
  | nil => exact ⟨_,List.mem_cons_self,by simp⟩
  | cons b bs ih =>
    obtain ⟨v,tail,eq⟩ := ih (w := fun i => w (i+1)) (fun i lt => mem (i+1) (by simpa))
    rw [choices]
    refine ⟨front (w 0) v,List.mem_flatMap.mpr
      ⟨w 0,mem 0 (by simp),List.mem_map_of_mem tail⟩,?_⟩
    intro i lt
    cases i with
    | zero => rfl
    | succ i => exact eq i (by simpa using lt)

def interval (b : Bounds) : List Int :=
  (List.range (b.hi-b.lo+1).toNat).map fun (k : Nat) => b.lo + k

theorem mem_interval {b : Bounds} {i : Int} (small : b.Ordered) :
    i ∈ interval b ↔ b.Has i := by
  simp only [interval,List.mem_map,List.mem_range,Bounds.Has]
  unfold Bounds.Ordered SignedScale.Word at small
  unfold SignedScale.Word
  constructor
  · rintro ⟨j,lt,rfl⟩
    omega
  intro ok
  exact ⟨(i-b.lo).toNat,by omega,by omega⟩

theorem computed_eq (ord : Ordered d m xs)
    (counters : ∀ j < d, ns j = ms j) (values : ∀ j < m, h j = g j) :
    (Checked ns h m xs ↔ Checked ms g m xs) ∧
    ∀ j < m+xs.length, eval ns h m xs j = eval ms g m xs j := by
  induction xs generalizing h g m with
  | nil => exact ⟨Iff.rfl,values⟩
  | cons o xs ih =>
    rw [Ordered] at ord
    have eq : o.value ns h = o.value ms g := by
      cases o with
      | count i => exact congrArg Int.ofNat (counters i ord.1)
      | add x y | sub x y | mul x y | div x y | rem x y =>
        simp only [Op.value,values x ord.1.1,values y ord.1.2]
    have dom : o.Domain h ↔ o.Domain g := by
      cases o with
      | div x y | rem x y => simp only [Op.Domain,values x ord.1.1,values y ord.1.2]
      | _ => exact Iff.rfl
    have same : ∀ j < m+1, advance ns h m o j = advance ms g m o j := by
      intro j lt
      unfold advance
      split
      · exact eq
      exact values j (by omega)
    obtain ⟨ok,next⟩ := ih ord.2 same
    simp only [Checked,eval,eq,dom,ok,List.length_cons]
    exact ⟨trivial,fun j lt => next j (by omega)⟩

def Shape.Point (q : Shape) (ns : Nat → Nat) (h : Nat → Int) :=
  Checked ns h q.factors.length q.ops ∧ q.Casts (q.results ns h) ∧ Fits q (q.results ns h)

instance decideChecked (ns : Nat → Nat) (h : Nat → Int) (m : Nat) :
    (xs : List Op) → Decidable (Checked ns h m xs)
  | [] => isTrue True.intro
  | o::xs =>
    letI := decideChecked ns (advance ns h m o) (m+1) xs
    by rw [Checked]; infer_instance

instance (q : Shape) (ns : Nat → Nat) (h : Nat → Int) : Decidable (q.Point ns h) := by
  unfold Shape.Point Shape.Casts Fits Projection.Word
  infer_instance

theorem Shape.point_congr (bound : q.Bounded)
    (counts : ∀ j < q.loops.length, ns j = ms j) (args : ∀ j < q.factors.length, h j = g j) :
    q.Point ns h ↔ q.Point ms g := by
  obtain ⟨ok,eq⟩ := computed_eq bound.2.2.2.2.2.2.1 counts args
  have ends (i : Nat) (m : i < 6) :
      q.results ns h (q.ends.slot i) = q.results ms g (q.ends.slot i) :=
    eq _ (bound.2.2.2.2.2.2.2 i (List.mem_range.mpr m))
  have casts : q.Casts (q.results ns h) ↔ q.Casts (q.results ms g) := by
    unfold Shape.Casts
    apply forall_congr'
    intro i
    exact forall_congr' fun m => by rw [ends i (List.mem_range.mp m)]
  have same : q.ends.read (q.results ns h) = q.ends.read (q.results ms g) := by
    unfold Ends.read
    have a := ends 0 (by decide)
    have b := ends 1 (by decide)
    have d := ends 2 (by decide)
    have e := ends 3 (by decide)
    have f := ends 4 (by decide)
    have g := ends 5 (by decide)
    simp only [Ends.slot] at a b d e f g
    rw [a,b,d,e,f,g]
  rw [Shape.Point,Shape.Point,ok,casts,Fits,Fits,same]

def Shape.Finite (q : Shape) :=
  ∀ ns ∈ choices (fun b => List.range (seed b q.u q.v)) q.loops,
  ∀ c ∈ choices interval q.factors, q.Point ns c

instance (q : Shape) : Decidable q.Finite := by unfold Shape.Finite; infer_instance

theorem Shape.finite_iff (bound : q.Bounded) : q.Finite ↔ q.Safe := by
  have ok (i : Nat) (lt : i < q.factors.length) := bound.2.2.2.2.2.1 q.factors[i]
    (List.getElem_mem lt)
  constructor
  · intro all ns c cnt inp
    obtain ⟨ms,hit,eq⟩ := choice_cover (bs := q.loops)
      (f := fun b => List.range (seed b q.u q.v)) (w := ns)
      (fun i lt => List.mem_range.mpr (cnt i lt))
    obtain ⟨g,mem,same⟩ := choice_cover (bs := q.factors) (f := interval) (w := c)
      (fun i lt => (mem_interval (ok i lt)).mpr (inp i lt))
    exact (Shape.point_congr bound eq same).mp (all ms hit g mem)
  intro safe ns hit c mem
  exact safe ns c (fun i lt => List.mem_range.mp (choice_mem hit i lt))
    (fun i lt => (mem_interval (ok i lt)).mp (choice_mem mem i lt))

end Makoto.S1.SignedTree
