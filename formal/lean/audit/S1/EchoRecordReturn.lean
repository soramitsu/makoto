import EchoRecordFrame

/-! Returning the exclusive payload through the actual call stack. -/
namespace Makoto.S1.EchoLock.Record
open Schema Raw Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000

variable {p : Schema.Program} {f g : Func} {fp gp : Spans} {t : Store}
  {r s x y : Int} {v : V} {b : Budget} {n ticks : Nat}

theorem release (ok : Good p g t) (root : t.locals[0]? = some v) (live : v.live = true) :
    ∃ z, Calls.collect [] targets t = some ([(some ⟨0,[]⟩,v)],z) ∧
      Calls.seen [] 0 z.locals = [] ∧ z.retired = [] := by
  let z := {t with locals := t.locals.set 0 empty,tickets := t.tickets.filter (·.dst != 0)}
  have bound := (List.getElem?_eq_some_iff.mp root).choose
  have out : take t ⟨0,[]⟩ false = some (v,z) := by
    simp only [take,Full.partly,Full.cut,Full.locate,root]
    simp [Full.get,Full.resolve,patch,Store.replace,bound,z,live,guard]
  refine ⟨z,by simp [targets,Calls.collect,out,guard],?_,ok.retired⟩
  rw [Calls.seenAll]
  apply List.flatMap_eq_nil_iff.mpr
  intro w inside
  obtain ⟨i,found⟩ := List.mem_iff_getElem?.mp inside
  by_cases eq : i = 0
  · simp [z,eq,bound] at found
    subst w
    simp [empty,Value.owners,Kind.owns]
  · apply ok.free i
    simpa [z,Ne.symm eq] using found

theorem restored (x y : Int) (live : v.live = true) :
    Calls.resume (frame empty x y) none [(some ⟨0,[]⟩,v)] Full.unit = some (store v x y) := by
  have put : give (store empty x y) ⟨0,[]⟩ v = some (store v x y) := by
    simp only [give,rowAt,Full.cut,assign,Full.locate,store]
    simp [Full.get,Full.resolve,empty,Value.kind,Kind.row,patch,Store.replace,guard,live,
      Value.owners,Kind.owns]
    rfl
  simp [frame,Calls.resume,Calls.restore,Calls.result,put,guard]

theorem leave (h : Shape p f g fp gp) (ok : Good p g t)
    (root : t.locals[0]? = some v) (live : v.live = true) (depth : 2 ≤ b.depth) :
    Calls.perform p (memory (frame empty x y) (b.depth-2) t) (.Return none) =
      .ok {data := outer v x y b} := by
  obtain ⟨z,outs,free,dead⟩ := release ok root live
  have value : fits p false 64 g.ret Full.unit = true := by rw [h.ret];rfl
  have sp : b.depth-2+1 = b.depth-1 := by omega
  let init := memory (frame empty x y) (b.depth-2) t
  change Calls.perform p init _ = _
  simp only [Calls.perform,show init.live.fid = 16 from rfl,h.helper,must,bind,Except.bind]
  change Calls.answer p init t Full.unit = _
  simp only [Calls.answer,init,memory,h.helper,must,bind,Except.bind,outs,free,value,
    restored x y live,dead,sp,show Full.unit.live = true by simp [Full.unit,Value.live,Value.every,filled]]
  rfl

theorem rootType (h : Shape p f g fp gp) (valid : StatsRefinement.Valid p 2 v) :
    Fit p (.Refined 2) v ∧ v.live = true ∧ v.owners = [] ∧
    Calls.intact p f (store v x y) 0 = true := by
  have fit := Static.hasFits (StatsRefinement.carrier h.stats).1 valid.1
  have idx : (f.locals[0]?).map (·.ty) = some (.Refined 2) := by
    rw [← List.getElem?_map,h.rootTypes]
    rfl
  obtain ⟨d,found,ty⟩ := Option.map_eq_some_iff.mp idx
  obtain ⟨r,s,rfl,hr,hs⟩ := (StatsRefinement.typed_iff h.stats).mp valid.1
  refine ⟨statsFit h.stats hr hs,statsLive ..,statsFree ..,?_⟩
  change ((stats r s).live && (f.locals[0]?).any (fun d => fits p false 64 d.ty (stats r s))) = true
  rw [statsLive,found]
  change fits p false 64 d.ty (stats r s) = true
  rw [ty]
  exact fit

end Makoto.S1.EchoLock.Record
