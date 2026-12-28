import HostLocalTree
import HostStatsReserve
import EchoRecordSafe

/-! Ordinary entry at the mutex callback can be checked without a live
    mutex. Restoring the exclusive argument is witnessed by the final
    store. A scheduler still has to transfer this result to the cell. -/
namespace Makoto.S1.HostLive.StaticFlow.EchoReserve.Callback
open Schema Raw Full EchoLock EchoLock.Record
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 6000

def check (p : Schema.Program) : Bool :=
  recognized p && (p.fns[16]?).any (·.intrinsic.isNone) &&
    (p.fns[13]?).any (fun f => match f.ensures with
      | [⟨e,.Refinement,_⟩] => Goal.Package.Counter.invariant EchoLock.layout 2 e
      | _ => false) &&
    (beginAt machine p 13).any (LocalReplay.tree p ⟨26,2⟩ 26)

variable {p : Schema.Program} {f g : Func} {fp gp : Spans}
  {args : List Full.Value} {r s x y : Int}

private theorem numbers (h : Shape p f g fp gp) (ok : Static.Admissible p f args) :
    ∃ r s x y, args = [EchoLock.stats r s,Record.word x,Record.word y] ∧ Word r ∧ Word s ∧ Word x ∧ Word y := by
  have len : args.length = 3 := by rw [ok.count,h.rootParams]; rfl
  have slot (i : Nat) (a : Full.Value) (ty : Schema.Ty) (at' : args[i]? = some a)
      (look : parameterTypes[i]? = some ty) : Static.Has p false ty a := by
    rw [← h.rootTypes,List.getElem?_map] at look
    obtain ⟨d,found,rfl⟩ := Option.map_eq_some_iff.mp look
    exact Static.fitsHas (ok.typed _ _ _ at' found)
  match args,slot with
  | [pair,a,b],slot =>
    have datum := slot 0 pair (.Refined 2) rfl rfl
    have first := slot 1 a (.Int .U64) rfl rfl
    have last := slot 2 b (.Int .U64) rfl rfl
    obtain ⟨r,s,rfl,hr,hs⟩ := (StatsRefinement.typed_iff h.stats).mp datum
    cases first with
    | gap bad => contradiction
    | number hx =>
      cases last with
      | gap bad => contradiction
      | number hy => exact ⟨r,s,_,_,rfl,hr,hs,hx,hy⟩
  | [],_ | [_],_ | [_,_],_ | _::_::_::_::_,_ => simp at len

def first (fp : Spans) : Config Window := ⟨Raw.start machine 13 (closureCode fp),[],0⟩

private theorem shallow (h : Shape p f g fp gp) (notHost : g.intrinsic = none) :
    LocalReplay.firstStops p (Calls.boot f 13 (store (EchoLock.stats r s) x y) ⟨0,1⟩)
      (first fp).live.stack = true := by
  have op : Calls.opOf g = none := by simp [Calls.opOf,h.helperCode]
  have noOutput : Calls.output g none paramsIn [] = none := by simp [Calls.output,h.helperCode]
  have no : Calls.readTarget g none paramsIn [] = false := by simp [Calls.readTarget,h.helperCode]
  let a := outer (EchoLock.stats r s) x y ⟨0,1⟩
  have boot : Calls.boot f 13 (store (EchoLock.stats r s) x y) ⟨0,1⟩ = a := by
    simp only [Calls.boot,Calls.viewsOf,Calls.loansOf,Calls.mutsOf,h.rootParams]
    rfl
  have loan : Calls.lend p (Calls.elems p g) a.live.store 0 g.params paramsIn =
      some ([EchoLock.stats r s,Record.word x,Record.word y],[],targets,store empty x y) := transfer h
  have stopped : Calls.perform p a (.Call none (.Fn 16) paramsIn []) = .error .limit := by
    simp only [Calls.perform,show a.live.fid = 13 from rfl,h.root,must,bind,Except.bind]
    change Calls.reach p a none 16 paramsIn [] = _
    simp only [Calls.reach,h.helper,must,bind,Except.bind,op,noOutput,no,Bool.false_eq_true,ite_false]
    simp only [Calls.call,h.helper,must,bind,Except.bind,h.sig,loan,require]
    rfl
  rw [boot]
  change (!Machine.marked p callKind && LocalReplay.plain p callKind &&
    match Calls.perform p a (.Call none (.Fn 16) paramsIn []) with
    | .error .limit => true
    | _ => false) = true
  rw [stopped]
  change (!Machine.marked p (.Call none (.Fn 16) paramsIn []) &&
    LocalReplay.plain p (.Call none (.Fn 16) paramsIn []) && true) = true
  simp [Machine.marked,LocalReplay.plain,h.helper,notHost,op,noOutput,no]

theorem trace (h : Shape p f g fp gp) (notHost : g.intrinsic = none)
    (tree : LocalReplay.tree p ⟨26,2⟩ 26 (first fp) = true)
    (hr : Word r) (hs : Word s) (hx : Word x) (hy : Word y) :
    ∃ log, LocalReplay.Checked p 13 f [EchoLock.stats r s,Record.word x,Record.word y] 26 26 log
      (first fp) (store (EchoLock.stats r s) x y) ∧ log.value = Full.unit ∧
      (log.frames.getLast?.bind (fun a => a.store.locals[0]?)) = some (recValue r s x y) := by
  have start : beginAt machine p 13 = some (first fp) := by simp [beginAt,h.root,h.rootCode,first]
  have prep := startStore h hr hs hx hy
  obtain ⟨out,run,ret,slot⟩ := EchoLock.Record.window h hr hs hx hy (b := ⟨26,2⟩) (n := 26)
    (by decide) (by decide) (by decide)
  simp only [Calls.enter,show ¬ (2:Nat) = 0 by decide,ite_false,h.root,start,prep] at run
  refine ⟨_,⟨h.root,start,prep,shallow h notHost,LocalReplay.fromDrive tree run⟩,ret,?_⟩
  have boot := Calls.bootFirst (fid := 13) (b := ⟨26,2⟩) (input := Calls.noInput) prep
  have correct := Full.correct Calls.lawful (boot.1.symm ▸ boot.2) run
  obtain ⟨pref,done,_⟩ := correct.2.2.2.2
  simpa [done] using slot

open Goal Goal.Package.Counter in
private theorem clause [Meaning] {w : Goal.View} {e : Spec}
    (ok : Goal.Package.Counter.invariant EchoLock.layout 2 e = true) :
    (mean p w e).yes := by
  have part {j : Nat} {q : Spec} (test : throughBase EchoLock.layout 2 j q = true) :
      mean p w q = .unit := by
    unfold throughBase at test
    split at test <;> try contradiction
    simp [mean,Image.unit]
  unfold Goal.Package.Counter.invariant at ok
  split at ok <;> try contradiction
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
  rw [mean,part a,part b]
  simp [meanBinary,intOp,Image.yes,compared]

/-- The final mutable slot has the exact saturating value even if no
    refinement was assumed on input. This proves the actual ordering
    separately from the generic interpretation of coercions. -/
theorem runs [Goal.Meaning] (ok : check p = true)
    (hr : Word r) (hs : Word s) (hx : Word x) (hy : Word y)
    (input : Calls.Oracle) (obs : Machine.Obs) (w : Effects.World) (b : Budget)
    (depth : 0 < b.depth) (limit : Bool) (n : Nat)
    (time : limit = false → 2 ≤ b.depth ∧ 26 ≤ b.steps ∧ 26 ≤ n) :
    let vs := [EchoLock.stats r s,Record.word x,Record.word y]
    Machine.VC.satisfies p 13 vs input obs w b n limit
      (fun p f _ m _ v => v = Full.unit ∧ Goal.Promises p f vs m.live.store v ∧
        Goal.slot m.live.store 0 = recValue r s x y ∧
        StatsRefinement.Valid p 2 (Goal.slot m.live.store 0)) := by
  simp only [check,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨shape,plain⟩,contract⟩,tree⟩ := ok
  obtain ⟨f,g,fp,gp,h⟩ := structural shape
  have start : beginAt machine p 13 = some (first fp) := by simp [beginAt,h.root,h.rootCode,first]
  simp only [h.root,h.helper,start,Option.any_some,Option.isNone_iff_eq_none] at plain tree contract
  obtain ⟨log,test,value,slot⟩ := trace h plain tree hr hs hx hy
  refine ⟨depth,f,first fp,_,h.root,start,test.prepare,fun tape => ?_⟩
  have lifted := LocalReplay.checkedRun test depth time input w tape
  dsimp only
  split
  · rename_i ran
    rw [ran] at lifted
    exact lifted
  · rename_i out ran
    rw [ran] at lifted
    have distinct := Calls.bootFirst (fid := 13) (b := b) (input := input) test.prepare
    have correct := Machine.correct (distinct.1.symm ▸ distinct.2) ran
    obtain ⟨pref,done,_⟩ := correct.2.2.2.2
    obtain ⟨frames,ret,_⟩ := lifted
    have root : out.memory.calls.live.store.locals[0]? = some (recValue r s x y) := by
      rw [← frames,done] at slot
      simpa using slot
    have equal : Goal.slot out.memory.calls.live.store 0 = recValue r s x y := by
      simp [Goal.slot,root]
    refine ⟨correct,ret.trans value,?_,equal,equal.symm ▸ validResult h.stats hr hs hx hy⟩
    intro c mem
    split at contract <;> try contradiction
    rename_i ensures
    rw [ensures,List.mem_singleton] at mem
    subst c
    exact clause contract

theorem uniform [Goal.Meaning] (ok : check p = true) : Uniform p 13 := by
  have shape := ok
  simp only [check,Bool.and_eq_true] at shape
  obtain ⟨f,g,fp,gp,h⟩ := structural shape.1.1.1
  intro f' idx args good _
  cases Option.some.inj (h.root.symm.trans idx)
  obtain ⟨r,s,x,y,rfl,hr,hs,hx,hy⟩ := numbers h good
  refine ⟨2,26,fun input obs w b depth limit n time => ?_⟩
  have done := runs ok hr hs hx hy input obs w b depth limit n (by
    intro low
    obtain ⟨room,steps,long⟩ := time low
    exact ⟨room,steps,by omega⟩)
  apply Wrapper.consequence h.root done
  exact fun _ _ _ _ h => h.2.1

#print axioms runs
#print axioms uniform

end Makoto.S1.HostLive.StaticFlow.EchoReserve.Callback
