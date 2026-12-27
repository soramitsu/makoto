import HostHeapVecLine

/-! An ordinary argument may be read by any number of fallible
    allocations. Keep its value when no instruction moves it or writes
    the slot, including after a move and drop of an allocated result. -/
namespace Makoto.S1.HostReserve.StaticBox.Keep
open Schema Raw Full HostLive HostBox
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {obs : Obs} {p : Schema.Program} {f : Func} {s : Memory obs}
  {b : Budget} {c : Config Window} {x next : Window} {op : StmtKind}
  {site : Nat} {loc : Span} {st u : Static.St} {j l i : Nat}
  {o : Schema.Operand} {oracle : Oracle}

def edge (p : Schema.Program) (f : Func) (st : Static.St) : StmtKind → Option Static.St
  | .Call (some l) (.Fn i) [.Value o] [] => BoxOracle.check p f st l i o
  | .Let dst (.Use (.Move src)) => StaticVec.relocate p f st src dst
  | .Drop ⟨dst,[]⟩ => Static.atomic p f st (.Drop ⟨dst,[]⟩)
  | _ => none

/-- Reuse the view preservation proof for an untouched slot. The only
    difference in this auxiliary call is the list checked by clear. -/
theorem unmodified {t : BoxOracle.State} (other : j ∉ Calls.touched op)
    (ok : HostBox.allocate oracle p s op = some t) :
    t.store.locals[j]? = s.host.calls.live.store.locals[j]? := by
  let m := s.host.calls
  let alt : Memory obs :=
    {s with host := {s.host with calls := {m with live := {m.live with views := [j]}}}}
  have clear : HostBox.clear alt.host.calls op = true := by
    unfold HostBox.clear
    apply List.all_eq_true.mpr
    intro k inside
    have ne : k ≠ j := by rintro rfl; contradiction
    change (![j].contains k) = true
    simp [ne]
  have same : HostBox.allocate oracle p alt op = some t := by
    have safe := (HostBox.allocated ok).choose_spec.choose_spec.choose_spec.2.1
    simp only [HostBox.allocate,clear,safe] at ok ⊢
    exact ok
  exact (HostBox.views same).2 j (List.mem_singleton_self _)

private theorem allocated {t : BoxOracle.State}
    (checked : BoxOracle.check p f st l i o = some u)
    (run : HostReserve.perform oracle p s (call l i o) = .ok {data := commit s t}) :
    HostBox.allocate oracle p s (call l i o) = some t := by
  simp only [BoxOracle.check,BoxOracle.inputType,Option.bind_eq_bind,
    Option.bind_eq_some_iff] at checked
  obtain ⟨ty,⟨g,found,checked⟩,_⟩ := checked
  split at checked <;> try contradiction
  split at checked <;> try contradiction
  simp only [Option.bind_eq_some_iff,Calls.guarded] at checked
  have route : Calls.opOf g = some .BoxTryNew := checked.choose_spec.1.1
  have tag : g.intrinsic = some (.Heap .BoxTryNew) := by
    unfold Calls.opOf at route
    split at route <;> try contradiction
    cases route
    assumption
  have skip : HostReserve.marked p (call l i o) = false :=
    by simp [HostReserve.marked,call,found,tag]
  have take : HostBox.marked p (call l i o) = true :=
    by simp [HostBox.marked,call,found,tag]
  rw [HostReserve.perform,if_neg (by simp [skip]),HostBox.perform,if_pos take] at run
  split at run <;> try contradiction
  rename_i a success
  have eq : box (commit s a) = box (commit s t) :=
    congrArg (fun d : HostBox.Change obs => box d.data) (Except.ok.inj run)
  exact success.trans (congrArg some eq)

private theorem ordinary {t : Store}
    (plain : (∃ a d, op = StaticVec.moveOp a d) ∨ ∃ d, op = .Drop ⟨d,[]⟩)
    (other : j ∉ Calls.touched op)
    (run : HostReserve.perform oracle p s op = .ok {data := StaticVec.update s t}) :
    t.locals[j]? = s.host.calls.live.store.locals[j]? := by
  have route : HostReserve.perform oracle p s op =
      HostBox.ordinary s (Machine.ordinary s.host (Calls.perform p s.host.calls op)) := by
    rcases plain with ⟨_,_,rfl⟩ | ⟨_,rfl⟩ <;> rfl
  rw [route] at run
  cases step : Calls.perform p s.host.calls op with
  | error =>
    rw [step] at run
    contradiction
  | ok reached =>
    rw [step] at run
    have eql : reached.data.live.store = t :=
      congrArg (fun q : HostBox.Change obs => q.data.host.calls.live.store) (Except.ok.inj run)
    rw [← eql]
    rcases plain with ⟨_,_,rfl⟩ | ⟨_,rfl⟩
    all_goals
      simp only [StaticVec.moveOp,Calls.perform,bindOk,reqOk,mustOk,pureOk] at step
      obtain ⟨g,_,_,_,d,ran,rfl⟩ := step
      exact (Calls.insideSame other ran).2

theorem progress
    (live : StaticSite.Frame p f (Calls.viewsOf f) st s.host.calls)
    (closed : Static.Closed p f) (stock : 0 < s.stock.length)
    (ok : edge p f st op = some u) (quiet : Calls.gentle f op = true)
    (other : j ∉ Calls.touched op) (oracle : Oracle) :
    ∃ t : BoxOracle.State, HostReserve.perform oracle p s op = .ok {data := commit s t} ∧
      StaticSite.Frame p f (Calls.viewsOf f) u (Machine.put s.host.calls t.store) ∧
      Calls.Fixed p f s.host.calls.live.store t.store ∧
      t.store.locals[j]? = s.host.calls.live.store.locals[j]? ∧
      s.stock.length ≤ t.stock.length+1 ∧
      ∀ site loc, Raw.plan p {} ⟨op,site,loc⟩ = .next := by
  unfold edge at ok
  split at ok <;> try contradiction
  · obtain ⟨id,ids,names⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos stock)
    obtain ⟨t,ran,frame,fixed,response⟩ := StaticBox.progress (s := s) closed live names ok quiet oracle
    exact ⟨t,ran,frame,fixed,unmodified other (allocated ok ran),BoxOracle.enough response,
      nextOp ok⟩
  · obtain ⟨t,ran,frame,fixed,_⟩ := StaticVec.moveStep (s := s) closed live ok oracle
    exact ⟨⟨t,s.next,s.stock⟩,ran,frame,fixed,ordinary (.inl ⟨_,_,rfl⟩) other ran,
      Nat.le_succ _,fun _ _ => rfl⟩
  · obtain ⟨t,ran,frame,fixed,_⟩ := StaticVec.Line.dropStep (s := s) closed live quiet ok oracle
    exact ⟨⟨t,s.next,s.stock⟩,ran,frame,fixed,ordinary (.inr ⟨_,rfl⟩) other ran,
      Nat.le_succ _,fun _ _ => rfl⟩

#print axioms progress
end Makoto.S1.HostReserve.StaticBox.Keep
