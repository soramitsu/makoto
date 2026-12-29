import HostHeapAcrossInvoke

/-! Ordinary local use and whole-local drop can surround a call at
    any level. Neither operation consumes a fresh name or an answer. -/
namespace Makoto.S1.HostReserve.StaticBox.Across
open Schema Raw Full HostLive HostBox
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {st u : Static.St}
  {op : StmtKind} {site : Nat} {loc : Span} {j : Nat} {arg : Schema.Operand}

def localStep (p : Schema.Program) (f : Func) (st : Static.St) : StmtKind → Option Static.St
  | .Let j (.Use arg) => do
    guard (Calls.gentle f (.Let j (.Use arg)) = true)
    let (ty,z) ← Static.operand p f st arg
    Static.bind p f z j ty
  | .Drop ⟨j,[]⟩ => do
    guard (Calls.gentle f (.Drop ⟨j,[]⟩) = true)
    Static.atomic p f st (.Drop ⟨j,[]⟩)
  | _ => none

private theorem effect {obs : Obs} {s : Memory obs}
    (live : StaticSite.Frame p f (Calls.viewsOf f) st s.host.calls)
    (closed : Static.Closed p f) (ok : localStep p f st op = some u) (o : Oracle) :
    ∃ out, HostReserve.perform o p s op = .ok {data := put s 0 s.stock out} ∧
      Calls.Fixed p f s.host.calls.live.store out ∧
      StaticSite.Frame p f (Calls.viewsOf f) u (Machine.put s.host.calls out) ∧
      Raw.plan p {} ⟨op,site,loc⟩ = .next := by
  unfold localStep at ok
  split at ok <;> try contradiction
  · rename_i j arg
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,Prod.exists] at ok
    obtain ⟨_,quiet,ty,z,operand,binding⟩ := ok
    obtain ⟨v,r,read,good,mid⟩ := Static.operandOk live.model operand
    obtain ⟨t,stored,wrote,_,model⟩ := Static.entered' mid binding good
    refine ⟨t,?_,?_,live.put closed model ((live.tickets.read read).replaced stored),rfl⟩
    · have free : ((Calls.touched (.Let j (.Use arg))).all
          fun l => !s.host.calls.live.views.contains l) = true := by
        rw [live.shared]
        exact (Bool.and_eq_true_iff.mp quiet).1
      have step : Calls.inside f s.host.calls.live.store (.Let j (.Use arg)) = .ok {data := t} := by
        simp only [Calls.inside,Full.perform,compute,read,wrote,must,bind,Except.bind]
        rfl
      change HostBox.ordinary s (Machine.ordinary s.host
        (Calls.perform p s.host.calls (.Let j (.Use arg)))) = _
      rw [Calls.perform,live.active,free]
      simp only [must,require,ite_true,bind,Except.bind,step]
      rfl
    · intro q d atSlot slice
      have far : q ≠ j := by
        rintro rfl
        rw [Calls.boundFlat binding atSlot] at slice
        contradiction
      exact (Calls.operandStays read).trans (Calls.replaceSame far stored).stays
  · rename_i j
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded] at ok
    obtain ⟨_,quiet,checked⟩ := ok
    have safe := Static.atomicOk live.model checked
    cases result : dropAt s.host.calls.live.store ⟨j,[]⟩ with
    | none =>
      simp [Full.perform,result,must,Static.Safe,Static.Named,bind,Except.bind] at safe
    | some t =>
      have step : Full.perform f s.host.calls.live.store (.Drop ⟨j,[]⟩) = .ok {data := t} := by
        simp [Full.perform,result,must,bind,Except.bind,pure,Except.pure]
      rw [step] at safe
      have post : Static.After p f u {data := t} := safe
      have free : ((Calls.touched (.Drop ⟨j,[]⟩)).all
          fun l => !s.host.calls.live.views.contains l) = true := by
        rw [live.shared]
        exact (Bool.and_eq_true_iff.mp quiet).1
      refine ⟨t,?_,?_,live.put closed post.2.2 (live.tickets.atomic checked step),rfl⟩
      · change HostBox.ordinary s (Machine.ordinary s.host
          (Calls.perform p s.host.calls (.Drop ⟨j,[]⟩))) = _
        rw [Calls.perform,live.active,free]
        simp only [must,require,ite_true,bind,Except.bind,Calls.inside,step]
        rfl
      · intro l d decl slice
        exact Calls.insideStays (f := f) (k := .Drop ⟨j,[]⟩) (d := {data := t})
          (by simp [Calls.whole]) step

theorem ordinary (ok : localStep p f st op = some u) :
    Runs p f st [⟨op,site,loc⟩] u ⟨1,0,0⟩ := by
  intro obs s b fid x k saved tick rest decl standing live sync pos time depth stock o root
  obtain ⟨y,found,after⟩ := Series.head pos
  obtain ⟨t,ran,fixed,frame,plan⟩ :=
    effect (s := s) (site := site) (loc := loc) live (Calls.declaredParts decl).2.1 ok o
  have move : Raw.step machine p b {} (point fid x k saved tick) =
      ⟨.next,.running,point fid y k saved (tick+1)⟩ := by
    rw [Static.fetched' (c := point fid x k saved tick) (b := b) (k := k) rfl found time rfl,plan]
    rfl
  exact ⟨y,s.stock,t,after,Nat.le_refl _,fixed,frame,single (k := k) rfl found ran
    frame.shape move (.inl rfl)⟩

#print axioms ordinary

end Makoto.S1.HostReserve.StaticBox.Across
