import WeightedSyntax
import ProjectionRows

/-! Convert between live arrays and their Ukehi binders without
forgetting the position of a byte or its shared root. -/
namespace Makoto.S1.Weighted
open Projection
open Forest (Roots size)

def payload : Value → Int
  | .scalar (.num .u8 x) => x
  | _ => 0

structure Arrays (ns : List Nat) (a : Roots) : Prop where
  len : ∀ r, r < ns.length → (a r).length = size ns r
  bytes : ∀ r, r < ns.length → Forest.Bytes (a r)

def Reflects (ρ : Env) (ns : List Nat) (roots : Nat → Nat) (a : Roots) :=
  ∀ i, i < ns.length → ρ.lists (roots i) = (a i).map payload

variable {ns : List Nat} {a : Roots} {r : Nat} {ρ : Env} {rs : Nat → Nat}

theorem Arrays.array (h : Arrays ns a) (lt : r < ns.length) :
    Projection.Array (size ns r) ((a r).map payload) := by
  refine ⟨by rw [List.length_map,h.len r lt],?_⟩
  intro j lo hi
  rw [List.length_map] at hi
  have pos : j.toNat < (a r).length := by omega
  obtain ⟨x,eq,ok⟩ := h.bytes _ lt _ (List.getElem_mem pos)
  simp only [Makoto.Seq.get,lo,if_true,List.getD,List.getElem?_map,
    List.getElem?_eq_getElem pos,eq,Option.map,Option.getD,payload,Value.num]
  exact ok

theorem Arrays.zero (ns : List Nat) :
    Arrays ns (fun i => List.replicate (size ns i) (.num .u8 0)) := by
  refine ⟨fun _ _ => List.length_replicate,?_⟩
  intro i _ v mem
  exact ⟨0,(List.mem_replicate.mp mem).2,by decide⟩

def live (ρ : Env) (rs : Nat → Nat) : Roots := fun r => (ρ.lists (rs r)).map (Value.num .u8)

theorem live_ok (h : ∀ i, i < ns.length → Projection.Array (size ns i) (ρ.lists (rs i))) :
    Arrays ns (live ρ rs) := by
  refine ⟨fun i hi => by rw [live,List.length_map,(h _ hi).1],?_⟩
  intro i hi v mem
  obtain ⟨x,m,rfl⟩ := List.mem_map.mp mem
  obtain ⟨j,lt,eq⟩ := List.mem_iff_getElem.mp m
  have ok := (h i hi).2 j (by omega) (by omega)
  simp [Makoto.Seq.get,List.getD,lt,eq] at ok
  exact ⟨x,rfl,ok⟩

theorem live_reflects (ρ : Env) (ns : List Nat) (rs : Nat → Nat) :
    Reflects ρ ns rs (live ρ rs) := by
  intro i _
  simp [live,List.map_map,show payload ∘ Value.num .u8 = id from rfl]

theorem Reflects.lengths (h : Reflects ρ ns rs a) (ok : Arrays ns a) :
    ∀ i, i < ns.length → (ρ.lists (rs i)).length = size ns i := by
  intro i lt
  rw [h i lt,List.length_map,ok.len i lt]

theorem Reflects.get (h : Reflects ρ ns rs a) {l : Nest.Load} {k u : Nat}
    (ord : l.Bounded ns.length) (ok : Arrays ns a) (fit : l.Fits ns k u) :
    Makoto.Seq.get (ρ.lists (rs l.root)) ↑(l.index.atPoint k u) = l.value k u a ∧
      Word 8 (l.value k u a) := by
  have lt : l.index.atPoint k u < (a l.root).length := by rw [ok.len _ ord.1]; exact fit
  obtain ⟨x,eq,small⟩ := ok.bytes _ ord.1 _ (List.getElem_mem lt)
  rw [h _ ord.1]
  simp [Makoto.Seq.get,List.getD,Nest.Load.value,lt,eq,Value.num,payload]
  exact small

end Makoto.S1.Weighted
