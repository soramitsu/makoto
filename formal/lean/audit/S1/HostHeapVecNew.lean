import HostHeapStaticVecDrive
import HostStaticLocal

/-! Execute vec_new and the move into a mutable local. The new vector
    starts with no backing allocation, zero capacity, and no elements. -/
namespace Makoto.S1.HostReserve.StaticVec
open Schema Raw Full HostLive HostBox
set_option autoImplicit false
set_option maxHeartbeats 5000000

variable {obs : Obs} {p : Schema.Program} {f : Func} {s : Memory obs}
  {l i j src maker : Nat} {o : Schema.Operand} {st u z : Static.St}

def emptyVec : Full.Value := .node (.vec none 0) []

def newOp (src maker : Nat) : StmtKind := .Call (some src) (.Fn maker) [] []

def moveOp (src j : Nat) : StmtKind := .Let j (.Use (.Move src))

def build (p : Schema.Program) (f : Func) (st : Static.St) (src maker : Nat) :
    Option Static.St := do
  let g ← p.fns[maker]?
  let .Vec ty := g.ret | none
  guard (Calls.opOf g = some .VecNew ∧ g.name.modName = "@builtin" ∧
    g.isPublic ∧ g.params.isEmpty ∧ g.locals.isEmpty ∧ g.effects.isEmpty ∧ g.requires.isEmpty ∧
    Calls.declared p g ∧ Calls.gentle f (newOp src maker))
  Calls.deliver p f st (some src) (.Vec ty) []

def relocate (p : Schema.Program) (f : Func) (st : Static.St) (src j : Nat) :
    Option Static.St := do
  guard (Calls.gentle f (moveOp src j))
  let (ty,u) ← Static.operand p f st (.Move src)
  Static.bind p f u j ty

def update (s : Memory obs) (t : Store) : Memory obs :=
  commit s ⟨t,s.next,s.stock⟩

theorem buildStep (closed : Static.Closed p f)
    (live : StaticSite.Frame p f (Calls.viewsOf f) st s.host.calls)
    (ok : build p f st src maker = some u) (oracle : Oracle) :
    ∃ t, HostReserve.perform oracle p s (newOp src maker) = .ok {data := update s t} ∧
      StaticSite.Frame p f (Calls.viewsOf f) u (Machine.put s.host.calls t) ∧
      Calls.Fixed p f s.host.calls.live.store t ∧
      t.locals[src]? = some emptyVec ∧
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
  refine ⟨t,?_,live.put closed model (live.tickets.replaced stored),?_,Static.slotEq stored,?_⟩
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

private theorem movedFrom {t out : Store} {v : Full.Value}
    (read : readOperand t (.Move src) = some (v,out)) : t.locals[src]? = some v := by
  simp only [readOperand,load,locate,resolve,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at read
  obtain ⟨_,⟨_,⟨x,hit,_,rfl,_,get,rfl⟩,_,_,rfl⟩,_,_,rfl,_⟩ := read
  cases get
  exact hit

theorem moveStep (closed : Static.Closed p f)
    (live : StaticSite.Frame p f (Calls.viewsOf f) st s.host.calls)
    (ok : relocate p f st src j = some z) (oracle : Oracle) :
    ∃ t, HostReserve.perform oracle p s (moveOp src j) = .ok {data := update s t} ∧
      StaticSite.Frame p f (Calls.viewsOf f) z (Machine.put s.host.calls t) ∧
      Calls.Fixed p f s.host.calls.live.store t ∧
      t.locals[j]? = s.host.calls.live.store.locals[src]? := by
  simp only [relocate,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded] at ok
  obtain ⟨_,quiet,⟨ty,u⟩,operand,binding⟩ := ok
  obtain ⟨v,r,read,good,mid⟩ := Static.operandOk live.model operand
  obtain ⟨t,stored,wrote,_,model⟩ := Static.entered' mid binding good
  refine ⟨t,?_,live.put closed model ((live.tickets.read read).replaced stored),?_,
    (Static.slotEq stored).trans (movedFrom read).symm⟩
  · have free : ((Calls.touched (moveOp src j)).all
        fun l => !s.host.calls.live.views.contains l) = true := by
      rw [live.shared]
      exact (Bool.and_eq_true_iff.mp quiet).1
    have step : Calls.inside f s.host.calls.live.store (moveOp src j) = .ok {data := t} := by
      simp only [moveOp,Calls.inside,Full.perform,compute,read,wrote,must,bind,Except.bind]
      rfl
    have pureCall : Calls.perform p s.host.calls (moveOp src j) =
        .ok {data := Machine.put s.host.calls t} := by
      rw [Calls.perform,live.active,free]
      unfold moveOp at step ⊢
      simp only [must,require,ite_true,bind,Except.bind,step]
      rfl
    change HostBox.ordinary s (Machine.ordinary s.host
      (Calls.perform p s.host.calls (moveOp src j))) = _
    rw [pureCall]
    rfl
  · intro q d atSlot slice
    have far : q ≠ j := by
      rintro rfl
      rw [Calls.boundFlat binding atSlot] at slice
      contradiction
    exact (Calls.operandStays read).trans (Calls.replaceSame far stored).stays

#print axioms moveStep
#print axioms buildStep
end Makoto.S1.HostReserve.StaticVec
