import EchoStatsTrace
import EchoRecordRule

/-! Direct counter entry on arbitrary typed data and any host environment. -/
namespace Makoto.S1.HostLive.StaticFlow.StatsRun
open Schema Raw Full EchoLock.Record Goal.Package
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000

variable {p : Schema.Program} {g : Func} {args : List Full.Value} {r s x y : Int}

def Runs (p : Schema.Program) (i : Nat) (args : List Full.Value) (cost : Nat)
    (post : Store → Full.Value → Prop) : Prop :=
  ∀ input obs w (b : Budget), 0 < b.depth → ∀ (limit : Bool) (n : Nat),
    (limit = false → cost ≤ b.steps ∧ cost ≤ n) →
    Machine.VC.satisfies p i args input obs w b n limit (fun _ _ _ m _ => post m.live.store)

def Updated [Goal.Meaning] (p : Schema.Program) (g : Func) (args : List Full.Value)
    (t : Store) (v : Full.Value) : Prop :=
  v = Full.unit ∧ Goal.Promises p g args t v ∧ StatsRefinement.Valid p 2 (Goal.slot t 0) ∧
  ∃ r s x y, args = Counter.args EchoLock.layout r s x y ∧
    Word r ∧ Word s ∧ Word x ∧ Word y ∧
    t.locals[0]? = some (StatsRefinement.value EchoLock.layout
      (min (r+x) top) (min (s+y) (min (r+x) top)))

private theorem setup (h : Local p g) (kinds : slotKinds 3 g.locals = true)
    (hr : Word r) (hs : Word s) (hx : Word x) (hy : Word y) :
    Calls.prepare p g (Counter.args EchoLock.layout r s x y) = some (EchoLock.Record.initial r s x y) := by
  let h' := {g with params := g.params.map fun (q : Schema.Param) =>
    if q.mode = Schema.ParamMode.Ghost then q else {q with mode := .Value}}
  have first : typed p h' (EchoLock.Record.initial r s x y) = true := (initialGood h hr hs hx hy).typed
  have ps : h'.params = [⟨0,.Value⟩,⟨1,.Value⟩,⟨2,.Value⟩] := by
    dsimp only [h']
    rw [h.params]
    rfl
  have size : h'.locals.length = 18 := by
    have e := congrArg List.length h.locals
    rw [List.length_map] at e
    exact e
  have kinds' : slotKinds 3 h'.locals = true := kinds
  have free : (EchoLock.Record.initial r s x y).inventory = [] := by
    simp [EchoLock.Record.initial,Store.inventory,Store.ids]
    simp [empty,Value.owners,Kind.owns]
  change init p h' [EchoLock.stats r s,word x,word y] = _
  simp only [init,ps,size,List.length_cons,List.length_nil]
  simp [EchoLock.Record.initial] at first free
  simp [guard,kinds',first,free,EchoLock.Record.initial]

private theorem complete {t : Store} {b : Budget} {inp : Calls.Oracle}
    (idx : p.fns[16]? = some g) (h : Local p g) (decl : Counter.declared EchoLock.layout 2 g = true)
    (ok : EchoLock.Record.Good p g t) (root : t.locals[0]? = some (recValue r s x y))
    (valid : StatsRefinement.Valid p 2 (recValue r s x y)) :
    Calls.finish p (Calls.boot g 16 t b inp) Full.unit = true := by
  have free : Calls.seen [0] 0 t.locals = [] := by
    unfold Calls.seen
    apply List.flatMap_eq_nil_iff.mpr
    rintro ⟨v,i⟩ mem
    have found := List.mk_mem_zipIdx_iff_getElem?.mp mem
    simp [ok.free i v found]
  have intact : Calls.intact p g t 0 = true := by
    obtain ⟨d,e,f,tail,slots,ty,_,_⟩ := (Counter.parts decl).slots
    have live : (recValue r s x y).live = true := statsLive _ _
    have fit := Static.hasFits (StatsRefinement.carrier h.stats).1 valid.1
    simp only [Calls.intact,root,Option.any_some,live,slots,List.getElem?_cons_zero,ty,fit]
    rfl
  have noViews : Calls.viewsOf g = [] := by rw [Calls.viewsOf,h.params]; rfl
  have loans : Calls.loansOf g = [(0,some ⟨0,[]⟩)] := by
    rw [Calls.loansOf,Calls.mutsOf,h.params]
    rfl
  simp [Calls.finish,Calls.boot,noViews,loans,idx,(Counter.parts decl).ret,free,intact]
  exact ⟨by simp [Full.unit,Value.live,Value.every,filled],rfl⟩

theorem update [Goal.Meaning] (idx : p.fns[16]? = some g)
    (ok : EchoLock.Record.accept p g = true) (kinds : slotKinds 3 g.locals = true)
    (good : Static.Admissible p g args) : Runs p 16 args 24 (Updated p g args) := by
  obtain ⟨base,decl,sp,body⟩ := EchoLock.Record.check ok
  obtain ⟨r,s,x,y,rfl,hr,hs,hx,hy⟩ := argumentsOf base decl (Goal.suits good)
  obtain ⟨t,run,final,root⟩ := localRun base sp hr hs hx hy
  have valid := validResult base.stats hr hs hx hy
  have field : Goal.slot t 0 = StatsRefinement.value EchoLock.layout (min (r+x) top)
      (min (s+y) (min (r+x) top)) := by rw [Goal.slot,root]; rfl
  have post : Updated p g (Counter.args EchoLock.layout r s x y) t Full.unit :=
    ⟨rfl,(Counter.promises decl field).mpr ⟨rfl,by omega,rfl⟩,by rw [field]; exact valid,
      r,s,x,y,rfl,hr,hs,hx,hy,root⟩
  intro input obs w b depth limit n enough
  let q : StatsTrace.Request :=
    ⟨p,g,16,input,obs,w,b,limit,Updated p g (Counter.args EchoLock.layout r s x y),
      idx,by rw [Calls.viewsOf,base.params]; rfl⟩
  exact StatsTrace.lifted (q := q) (arg := none) (site := 23) (sp := sp 23)
    (xs := prefixCode sp) (s := EchoLock.Record.initial r s x y) (t := t) (u := t)
    (v := Full.unit) body (setup base kinds hr hs hx hy) run rfl final.typed
    (complete (b := b) (inp := input) idx base decl final root valid) post depth enough

#print axioms update
end Makoto.S1.HostLive.StaticFlow.StatsRun
