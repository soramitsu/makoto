import HostHeapExportCheck

/-! Every consumed parameter becomes a hole. Other live arguments
    retain their exact initial value and their disjoint owners. -/
namespace Makoto.S1.HostReserve.Shared.Export
open Schema Raw Full Raw.Full.SharedHeap
open Alias (Receipt)
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

structure Remaining (f : Func) (args : List Full.Value) (left : List Nat)
    (vs : List Full.Value) : Prop where
  size : vs.length = f.locals.length
  unique : left.Nodup
  active : ∀ i ∈ left, i < args.length
  slots : ∀ i, i < f.locals.length → vs[i]? = if i ∈ left then args[i]? else some empty

def inputs (f : Func) (args : List Full.Value) : Store :=
  ⟨args ++ List.replicate (f.locals.length - args.length) empty,[],[]⟩

variable {p : Schema.Program} {f : Func} {a : Interface} {args : List Full.Value}
    {s : Store} {left : List Nat} {i : Nat} {ty : Schema.Ty}

theorem atLocal (ok : typedAt f i ty = true) :
    i < f.locals.length ∧ ∃ d, f.locals[i]? = some d ∧ d.ty = ty := by
  simp only [typedAt,Option.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨d,found,_,typ⟩ := ok
  exact ⟨(List.getElem?_eq_some_iff.mp found).choose,d,found,typ⟩

theorem Remaining.shaped (h : Header p f a) (good : Static.Admissible p f args)
    (inv : Remaining f args left s.locals) : Full.typed p f s = true := by
  refine Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr inv.size,Static.zipAll.mpr ?_⟩
  intro j v d found slot
  rw [inv.slots j (List.getElem?_eq_some_iff.mp slot).choose] at found
  split at found
  · rename_i live
    have lt := inv.active j live
    obtain ⟨_,_,atD,typ⟩ := atLocal (h.typed j (good.count ▸ lt))
    rw [slot] at atD
    cases atD
    have value := Static.fitsHas (good.typed j v _ found slot)
    change fits p true 64 d.ty v = true
    rw [typ] at value ⊢
    exact Static.hasFits h.bounded (Static.widen value)
  cases found
  rfl

theorem Remaining.move (h : Header p f a) (good : Static.Admissible p f args)
    (inv : Remaining f args left s.locals) (on : i ∈ left) :
    ∃ x t, args[i]? = some x ∧ fits p false 64 a.ty x = true ∧ x.live = true ∧
      readOperand s (.Move i) = some (x,t) ∧ t.retired = s.retired ∧
      Remaining f args (left.erase i) t.locals := by
  have lt := inv.active i on
  have hit := List.getElem?_eq_getElem lt
  obtain ⟨inside,d,slot,typ⟩ := atLocal (h.typed i (good.count ▸ lt))
  have value := good.typed _ _ _ hit slot
  rw [typ] at value
  have live := good.live _ (List.getElem_mem lt)
  have current := (inv.slots i inside).trans ((if_pos on).trans hit)
  let t : Store := {s with locals := s.locals.set i empty, tickets := s.tickets.filter (·.dst != i)}
  refine ⟨_,t,hit,value,live,?_,rfl,⟨by simp [t,inv.size],inv.unique.erase i,
    fun j ip => inv.active j (List.mem_of_mem_erase ip),?_⟩⟩
  · obtain ⟨_,actual⟩ := List.getElem?_eq_some_iff.mp current
    simp [t,readOperand,load,locate,resolve,Full.get,actual,live,Store.replace,guard,inv.size,inside]
  intro j room
  by_cases same : j = i
  · subst j
    simp [t,inv.unique.not_mem_erase,inv.size,inside]
  simp only [t,List.getElem?_set_ne (Ne.symm same),List.mem_erase_of_ne same]
  exact inv.slots j room

theorem Remaining.empty (inv : Remaining f args [] s.locals) : s.ids = [] := by
  have eq : s.locals = List.replicate f.locals.length Full.empty := by
    apply List.ext_getElem
    · simp [inv.size]
    intro i lt lt'
    have slot := inv.slots i (by simpa only [inv.size] using lt)
    simpa only [List.getElem?_eq_getElem lt,List.not_mem_nil,if_false,Option.some.injEq,
      List.getElem_replicate] using slot
  simp [Store.ids,eq,Full.empty,Value.owners,Kind.owns]

#print axioms Remaining.shaped
#print axioms Remaining.move
end Makoto.S1.HostReserve.Shared.Export
