import HostHeapStorageLabels
import HostHeapVecNew

/-! Preserve all storage labels, including labels unrelated to the
    destination, through a constructor, local transfer or drop. -/
namespace Makoto.S1.HostReserve.StaticBox.Lap.Nested.Storage
open Early (Fits Exits Back)
open Unwind (Jump Result Scan merged joined result Allowed)
open StaticVec (label)
open Schema Raw Full HostLive HostBox
open Across (point put path Cost)
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
open StaticVec (newOp build emptyVec update)

variable {obs : Obs} {p : Schema.Program} {f : Func} {s : Memory obs}
    {st u : Static.St} {op : StmtKind} {site src maker : Nat} {loc : Span}

theorem localEffect (names : Named s)
    (live : StaticSite.Frame p f (Calls.viewsOf f) st s.host.calls)
    (closed : Static.Closed p f) (ok : Across.localStep p f st op = some u) (o : Oracle) :
    ∃ out, HostReserve.perform o p s op = .ok {data := put s 0 s.stock out} ∧
      Calls.Fixed p f s.host.calls.live.store out ∧
      StaticSite.Frame p f (Calls.viewsOf f) u (Machine.put s.host.calls out) ∧
      Valid out ∧ Raw.plan p {} ⟨op,site,loc⟩ = .next := by
  unfold Across.localStep at ok
  split at ok <;> try contradiction
  · rename_i j arg
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,Prod.exists] at ok
    obtain ⟨_,quiet,ty,z,operand,binding⟩ := ok
    obtain ⟨v,r,read,good,mid⟩ := Static.operandOk live.model operand
    obtain ⟨t,stored,wrote,_,model⟩ := Static.entered' mid binding good
    obtain ⟨value,named⟩ := Storage.operand names read
    refine ⟨t,?_,?_,live.put closed model ((live.tickets.read read).replaced stored),
      replaceEvery named value stored,rfl⟩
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
      refine ⟨t,?_,?_,live.put closed post.2.2 (live.tickets.atomic checked step),
        dropEvery names rfl result,rfl⟩
      · change HostBox.ordinary s (Machine.ordinary s.host
          (Calls.perform p s.host.calls (.Drop ⟨j,[]⟩))) = _
        rw [Calls.perform,live.active,free]
        simp only [must,require,ite_true,bind,Except.bind,Calls.inside,step]
        rfl
      · intro l d decl slice
        exact Calls.insideStays (f := f) (k := .Drop ⟨j,[]⟩) (d := {data := t})
          (by simp [Calls.whole]) step

theorem newEffect (names : Named s) (closed : Static.Closed p f)
    (live : StaticSite.Frame p f (Calls.viewsOf f) st s.host.calls)
    (ok : build p f st src maker = some u) (oracle : Oracle) :
    ∃ t, HostReserve.perform oracle p s (newOp src maker) = .ok {data := update s t} ∧
      StaticSite.Frame p f (Calls.viewsOf f) u (Machine.put s.host.calls t) ∧
      Calls.Fixed p f s.host.calls.live.store t ∧
      Valid t ∧
      ∀ site sp, Raw.plan p {} ⟨newOp src maker,site,sp⟩ = .next := by
  simp only [build,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨g,found,ok⟩ := ok
  split at ok <;> try contradiction
  rename_i ty ret
  simp only [Option.bind_eq_some_iff,Static.guarded,List.isEmpty_iff] at ok
  obtain ⟨_,⟨route,_,_,params,locals,_,_,decl,quiet⟩,delivery⟩ := ok
  have none := Calls.opBody route
  have op : g.intrinsic = some (.Heap .VecNew) := by
    unfold Calls.opOf at route
    split at route <;> try contradiction
    cases route
    assumption
  obtain ⟨_,_,binding⟩ := Calls.delivered delivery
  have good : Static.Has p false (.Vec ty) emptyVec :=
    .vec ⟨Nat.le_refl _,by decide⟩ (by simp)
  obtain ⟨t,stored,wrote,_,model⟩ := Static.entered' live.model binding good
  refine ⟨t,?_,live.put closed model (live.tickets.replaced stored),?_,replaceEvery names (by simp [emptyVec,Full.Value.every,label]) stored,?_⟩
  · have free : s.host.calls.live.views.contains src = false := by
      rw [live.shared]
      simpa [Calls.gentle,newOp,Calls.touched] using (Bool.and_eq_true_iff.mp quiet).1
    have fits : Full.fits p false 64 g.ret emptyVec = true :=
      Static.hasFits (Calls.declaredParts decl).2.1.ret (by rw [ret]; exact good)
    have frame := (Calls.declaredParts decl).2.2
    have pureCall : Calls.perform p s.host.calls (newOp src maker) =
        .ok {data := Machine.put s.host.calls t} := by
      simp only [newOp,Calls.perform,live.active,Calls.touched,Option.toList_some,
        List.flatMap_nil,List.append_nil,List.all_cons,List.all_nil,free,Bool.not_false,
        Bool.and_true,Calls.reach,found,must,require,ite_true,bind,Except.bind]
      simp only [route,Calls.serve,frame,params,locals,Calls.lend,Calls.operate,Calls.steady,
        Calls.answer,Calls.collect,Calls.seen,Calls.resume,Calls.restore,Calls.result,
        List.isEmpty_nil,List.length_nil,List.replicate_zero,Nat.zero_sub,List.nil_append,
        List.map_nil,List.all_nil,List.zipIdx_nil,List.flatMap_nil,found,
        free,guard,ite_true,Option.bind_some,
        Bool.and_true,Bool.true_and,must,require,bind,Except.bind]
      have initLive := Static.hasLive good
      unfold emptyVec at fits wrote initLive
      simp [fits,wrote,initLive,pure,Except.pure,Machine.put]
    simp only [HostReserve.perform,HostBox.perform,Machine.perform,
      show HostReserve.marked p (newOp src maker) = false by simp [HostReserve.marked,newOp,found,op],
      show HostBox.marked p (newOp src maker) = false by simp [HostBox.marked,newOp,found,op],
      show Machine.marked p (newOp src maker) = false by simp [Machine.marked,newOp,found,op],
      Bool.false_eq_true,ite_false,pureCall]
    rfl
  · intro q d atSlot slice
    have far : q ≠ src := by
      rintro rfl
      rw [Calls.boundFlat binding atSlot] at slice
      contradiction
    exact (Calls.replaceSame far stored).stays
  · intro site sp
    simp [newOp,Raw.plan,Raw.invoke,found,none]

#print axioms localEffect
#print axioms newEffect
end Makoto.S1.HostReserve.StaticBox.Lap.Nested.Storage
