import HostTypedRejoinSite

/-! Local postconditions for installing a live worker value in a fresh
    parent slot. The ordinary return primitive makes the same local edit.
    Worker retirements are accounted separately from this edit. -/
namespace Makoto.S1.Cooperative.Network.Typed.Rejoin
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

variable {s : Calls.State} {f : Func} {dst i : Nat} {ty : Schema.Ty}
    {p : Schema.Program} {out : Calls.Good}

theorem Slot.room (h : Slot f s dst ty) : dst < s.live.store.locals.length :=
  (List.getElem?_eq_some_iff.mp h.empty).choose

theorem Slot.views (h : Slot f s dst ty) : dst ∉ s.live.views :=
  fun mem => h.free (List.mem_append.mpr (.inl (List.mem_append.mpr (.inl mem))))

theorem Slot.assigned (h : Slot f s dst ty) (out : Calls.Good) :
    (write s dst out).live.store.locals[dst]? = some out.value :=
  List.getElem?_set_self h.room

theorem other (ne : i ≠ dst) :
    (write s dst out).live.store.locals[i]? = s.live.store.locals[i]? :=
  List.getElem?_set_ne (Ne.symm ne)

theorem Slot.writable (h : Slot f s dst ty) (live : out.value.live = true) :
    Calls.result s.live.views s.live.store out.value (some dst) =
      some {s.live.store with locals := s.live.store.locals.set dst out.value} := by
  have keep : s.live.store.tickets.filter (·.dst != dst) = s.live.store.tickets := by
    apply List.filter_eq_self.mpr
    intro ticket mem
    exact bne_iff_ne.mpr fun eq => h.free (List.mem_append.mpr (.inr
      (List.mem_flatMap.mpr ⟨ticket,mem,by simp [eq]⟩)))
  have gap : s.live.store.locals[dst]'h.room = Raw.Full.empty :=
    (List.getElem?_eq_some_iff.mp h.empty).choose_spec
  simp [Calls.result,Raw.Full.assign,Raw.Full.locate,gap,Raw.Full.resolve,Raw.Full.get,Raw.Full.patch,Store.replace,h.views,
    live,Raw.Full.Value.owners,Raw.Full.Kind.owns,keep,h.room,guard]

theorem Slot.typed (h : Slot f s dst ty) (idx : p.fns[s.live.fid]? = some f)
    (before : Calls.shape p s = true) (fit : fits p true 64 ty out.value = true) :
    Calls.shape p (write s dst out) = true := by
  simp only [Calls.shape,Calls.State.acts,write,Spawn.after,List.all_cons,idx,
    Raw.Full.typed,Bool.and_eq_true,beq_iff_eq,Static.zipAll,List.length_set] at before ⊢
  refine ⟨⟨before.1.1,?_⟩,before.2⟩
  intro i v d seen decl
  by_cases hit : i = dst
  · subst i
    cases Option.some.inj (seen.symm.trans (h.assigned out))
    obtain ⟨_,there,_,rfl⟩ := h.localAt
    cases Option.some.inj (there.symm.trans decl)
    exact fit
  rw [List.getElem?_set_ne (Ne.symm hit)] at seen
  exact before.1.2 i v d seen decl

theorem Slot.shared (h : Slot f s dst ty) (out : Calls.Good) :
    Calls.shared s.live.views 0 (write s dst out).live.store.locals =
      Calls.shared s.live.views 0 s.live.store.locals := by
  refine Calls.sharedSame (by simp [write,Spawn.after]) ?_
  intro i mem
  exact other fun eq => h.views (by simpa [eq] using mem)

theorem Slot.unchanged (h : Slot f s dst ty) (out : Calls.Good) :
    (write s dst out).tags = s.tags ∧ Spawn.aliases (write s dst out) = Spawn.aliases s := by
  have same : ∀ i ∈ s.live.views, (write s dst out).live.store.locals[i]? = s.live.store.locals[i]? :=
    fun _ mem => other (fun eq => h.views (eq ▸ mem))
  constructor
  · simp only [Calls.State.tags,Calls.State.acts,List.map_cons]
    exact congrArg (· :: s.saved.map Calls.tag) (Calls.tagSame (x := s.live) same)
  simp only [Spawn.aliases,Calls.State.acts,List.flatMap_cons]
  exact congrArg (· ++ _) (h.shared out)

#print axioms Slot.room
#print axioms Slot.views
#print axioms Slot.assigned
#print axioms other
#print axioms Slot.writable
#print axioms Slot.typed
#print axioms Slot.shared
#print axioms Slot.unchanged
end Makoto.S1.Cooperative.Network.Typed.Rejoin
