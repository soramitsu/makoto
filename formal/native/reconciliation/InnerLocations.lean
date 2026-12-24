import ExpandRows
import InnerRealized
/-! Both lists have 3,909 entries. Require an exact ordered match,
including repeated calls of the same kind within one decoder. -/
namespace NiuePay.InnerLocations
open InnerPaths InnerRequests
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 18000000

abbrev Key := String × String × Nat

def collect (decoder : String) (e : Event) : Option Key :=
  match e.action with
  | .helper k i => some (decoder,k,i)
  | _ => none

def key (s : Site) : Key := (s.decoder,s.name,s.ordinal)

def locations :=
  (InnerJoin.inventory.zip InnerPaths.inventory).flatMap fun (d,b) =>
    b.early.filterMap (collect d.name)

theorem exact_rows : locations = sites.map key := by rfl

def known (s : Site) :=
  (s.name == "CheckMOPSEnabled" && s.arguments.length == 0) || s.name == InnerExpand.name ||
  s.name == "DecodeBitMasks" || InnerSystem.access s

theorem covered : sites.all known = true := by decide +kernel

theorem found (j : Fin 3909) (e : Event) (mem : e ∈ (InnerChain.bodyAt j).early)
    (name : String) (i : Nat) (called : e.action = .helper name i) :
    ∃ s ∈ sites, known s = true ∧
      find sites (InnerChain.decoder j).name name i = some s := by
  have member : (InnerChain.decoder j,InnerChain.bodyAt j) ∈
      InnerJoin.inventory.zip InnerPaths.inventory := by
    have d : j.val < InnerJoin.inventory.length := by rw [InnerJoin.count]; exact j.isLt
    have p : j.val < InnerPaths.inventory.length := by rw [InnerPaths.count]; exact j.isLt
    have ok : j.val < (InnerJoin.inventory.zip InnerPaths.inventory).length := by
      rw [List.length_zip]; omega
    have h := List.getElem_mem ok
    rw [List.getElem_zip] at h
    exact h
  have loc : ((InnerChain.decoder j).name,name,i) ∈ locations := by
    exact List.mem_flatMap.mpr ⟨_,member,List.mem_filterMap.mpr ⟨e,mem,by simp [collect,called]⟩⟩
  rw [exact_rows] at loc
  obtain ⟨s,h,id⟩ := List.mem_map.mp loc
  refine ⟨s,h,List.all_eq_true.mp covered s h,?_⟩
  simp only [key,Prod.mk.injEq] at id
  rw [← id.1,← id.2.1,← id.2.2]
  exact matched s h

theorem prefix_reached {α : Type} (a : InnerRealized.Environment α)
    (j : Fin 3909) (s t : Store (InnerHandlers.World α)) (i : Nat)
    (hit : InnerRealized.outcome a j s true = (t,.out (.call i))) :
    source (InnerRealized.atDecoder a j false) (InnerChain.bodyAt j).early s = .ok t ∧
    (InnerJoin.select (InnerChain.decoder j) a.regs (InnerRealized.lengths a) false).2 =
      .call i := by
  rw [InnerRealized.decisions] at hit
  exact at_call (m := InnerRealized.atDecoder a j false) (code := InnerChain.bodyAt j)
    (out := (InnerJoin.select (InnerChain.decoder j) a.regs (InnerRealized.lengths a) false).2) hit

theorem valid {α : Type} (m : Machine α) (s : Store α) (reg : InnerSystem.State)
    (x : Site) (mem : x ∈ sites) :
    (x.name = "CheckMOPSEnabled" ∧ x.arguments = []) ∨
    (x.name = InnerExpand.name ∧ ∃ sh : InnerExpand.Shape, x.arguments = InnerExpand.terms sh) ∨
    (x.name = "DecodeBitMasks" ∧ ∃ d : InnerMasks.Decoder, x = InnerMasks.site d) ∨
    ∃ t, ∀ c, InnerSystem.transfer InnerSystem.rules reg c (request m s x c) = some t := by
  have h := List.all_eq_true.mp covered x mem
  unfold known at h
  simp only [Bool.or_eq_true,Bool.and_eq_true] at h
  rcases h with ((u|v)|w)|a
  · exact Or.inl ⟨eq_of_beq u.1,List.length_eq_zero_iff.mp (eq_of_beq u.2)⟩
  · have z : x ∈ sites.filter (fun a => a.name == InnerExpand.name) :=
      List.mem_filter.mpr ⟨mem,v⟩
    rw [← InnerExpand.coverage.2] at z
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp z
    exact Or.inr (Or.inl ⟨rfl,r.shape,rfl⟩)
  · have z : x ∈ sites.filter (fun a => a.name == "DecodeBitMasks") :=
      List.mem_filter.mpr ⟨mem,w⟩
    rw [← InnerMasks.exact_requests] at z
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp z
    exact Or.inr (Or.inr (Or.inl ⟨rfl,d,rfl⟩))
  · exact Or.inr (Or.inr (Or.inr (InnerSystem.total m s reg x (List.mem_filter.mpr ⟨mem,a⟩))))

#print axioms prefix_reached
#print axioms valid
#print axioms exact_rows
#print axioms covered
#print axioms found
end NiuePay.InnerLocations
