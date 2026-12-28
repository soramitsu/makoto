import HostWP

/-! A nested call returns a host result to its caller, which returns
    the received value. Check the exact set of possible answers, including
    negative ones, and refusals at the same executable call site. -/
namespace Makoto.S1.HostLive.Machine.Cases
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

private def span : Span := ⟨0,0,0⟩
private def external : Func := {
  name := ⟨"@builtin","os_unix_seconds"⟩
  isPublic := true
  test := false
  inlineAlways := false
  clearRegisters := false
  contractCases := []
  params := []
  ret := .Int .I64
  locals := []
  requires := []
  ensures := []
  traitContract := none
  decreases := []
  effects := [.Time]
  body := none
  intrinsic := some (.Host .UnixSeconds)
  mayDiverge := false
  span := ⟨4294967295,0,0⟩
}

private def call (id : Nat) : StmtKind := .Call (some 0) (.Fn id) [] []
private def ret : Stmt := ⟨.Return (some (.Copy 0)),1,span⟩
private def code (id : Nat) : Raw.Block := [⟨call id,0,span⟩,ret]
private def relay (name : String) (id : Nat) : Func :=
  {external with name := ⟨"probe",name⟩, isPublic := false, span := span, intrinsic := none, locals := [⟨.Temp 0,.Int .I64,false,false,span⟩], body := some (code id)}
private def outer := relay "outer" 1
private def inner := relay "inner" 2
private def prog : Schema.Program := ⟨"probe",[],[],[],[],[],[outer,inner,external],[],some 0⟩
private def budget : Raw.Budget := ⟨4,2⟩
private def initial : Store := {locals := [empty]}
private def start : Calls.State := Calls.boot outer 0 initial budget
private def nested : Calls.State := ⟨⟨1,initial,[],[],some 0⟩,Calls.noInput,[start.live],0⟩
private def haveResult (z : Int) : Store := {locals := [number z .I64]}
private def final (z : Int) := put start (haveResult z)
private def site : Site := ⟨.UnixSeconds,0,2,[],none,[]⟩
private abbrev PC := Raw.Config Raw.Block
private def first : PC := ⟨⟨0,[.block (code 1)],false,false⟩,[],0⟩
private def caller : Raw.Frame Raw.Block := ⟨0,[.block [ret]],false,false⟩
private def second : PC := ⟨⟨1,[.block (code 2)],false,false⟩,[caller],1⟩
private def third := after second [ret] []
private def fourth : PC := ⟨caller,[],3⟩
private def last : PC := ⟨⟨0,[.block []],false,false⟩,[],4⟩

variable {obs : Obs} {w : Effects.World} {Q : Goal Raw.Block} {u : Effects.World}
  {z : Int} {t : Store}

theorem entry :
    Calls.prepare prog outer [] = some initial ∧ Raw.beginAt Raw.source prog 0 = some first :=
  ⟨by cbv,rfl⟩

private theorem checkedSite : check prog nested (call 2) = some (inner,site) := by cbv

private theorem inRange :
    Raw.Data.inRange .I64 z = true ↔ Ty.i64.Fits z := by
  change Raw.Data.inRange .I64 z = true ↔ -9223372036854775808 ≤ z ∧ z ≤ 9223372036854775807
  simp [Raw.Data.inRange,Raw.Data.bits,Raw.Data.signed]
  omega

private theorem results : Post obs site initial w t u ↔
    u = HostDispatch.charged .UnixSeconds w ∧ ∃ z, Raw.Data.inRange .I64 z = true ∧ t = haveResult z := by
  have prep := (checked checkedSite).2.1
  constructor
  · intro post
    obtain ⟨r,ran⟩ := (exactStep prep).mpr post
    obtain ⟨admit,store,_⟩ := (completed prep).mp ran
    exact ⟨post.1,r.status,inRange.mpr admit.1.1,store⟩
  · rintro ⟨rfl,z,valid,rfl⟩
    have range := inRange.mp valid
    have allow : Host.Admitted obs site.call site.initial ⟨z,[]⟩ := by
      exact ⟨⟨range,.inr trivial⟩,by rw [if_pos (by decide)]; rfl,by intro h; contradiction,by intro h; contradiction⟩
    exact (exactStep prep).mp ⟨⟨z,[]⟩,(completed prep).mpr ⟨allow,rfl,rfl⟩⟩

private theorem callerEnter :
    WP Raw.source prog outer obs budget 4 first start w Q ↔
    WP Raw.source prog outer obs budget 3 second nested w Q := by
  have plain : Plain Raw.source prog first.live.stack := by
    change ∀ stmt next, some ((⟨call 1,0,span⟩ : Stmt),[ret]) = some (stmt,next) → _
    rintro _ _ eq
    cases eq
    rfl
  exact wpNext (t := nested) (adv := {}) (n := 3) (f := outer) (b := budget)
    (c := first) (m := start) plain rfl rfl rfl rfl

private theorem hostAt :
    WP Raw.source prog outer obs budget 3 second nested w Q ↔
    ∀ z, Raw.Data.inRange .I64 z = true →
      WP Raw.source prog outer obs budget 2 third (put nested (haveResult z))
        (HostDispatch.charged .UnixSeconds w) Q := by
  rw [wpHost (x := code 2) (stack := []) (i := 0) (sp := span) (next := [ret])
      rfl rfl checkedSite rfl]
  constructor
  · exact fun h z valid => h.2 _ _ (results.mpr ⟨rfl,z,valid,rfl⟩)
  · refine fun h => ⟨by decide,?_⟩
    intro t u post
    obtain ⟨rfl,z,valid,rfl⟩ := results.mp post
    exact h z valid

private theorem returning : Plain Raw.source prog [.block [ret]] := by
  change ∀ stmt next, some (ret,([] : Raw.Block)) = some (stmt,next) → _
  rintro _ _ h
  cases h
  rfl

private theorem live : (number z .I64).live = true := by
  simp [number,Raw.Full.Value.live,Raw.Full.Value.every,filled]

private theorem seen : Calls.seen [] 0 (haveResult z).locals = [] := by
  simp [Calls.seen,haveResult,numberFree]

private theorem fit (valid : Raw.Data.inRange .I64 z = true) :
    fits prog false 64 outer.ret (number z .I64) = true := by
  change (true && Raw.Data.inRange .I64 z) = true
  rw [valid]
  rfl

private theorem typed (valid : Raw.Data.inRange .I64 z = true) : Calls.shape prog (final z) = true := by
  change ((true && (true && Raw.Data.inRange .I64 z && true)) && true) = true
  rw [valid]
  rfl

private theorem read : readOperand (haveResult z) (.Copy 0) = some (number z .I64,haveResult z) := by cbv

private theorem resume :
    Calls.resume start.live (some 0) [] (number z .I64) = some (haveResult z) := by cbv

private theorem leave (valid : Raw.Data.inRange .I64 z = true) :
    WP Raw.source prog outer obs budget 2 third (put nested (haveResult z)) w Q ↔
    WP Raw.source prog outer obs budget 1 fourth (final z) w Q := by
  have act : effectAt Raw.source Calls.engine prog outer (put nested (haveResult z)) third.live.stack =
      .ok {data := final z} := by
    have answer : Calls.answer prog (put nested (haveResult z)) (haveResult z) (number z .I64)
        = .ok {data := final z} := by
      have enough : ((Calls.seen [] 0 (haveResult z).locals).isEmpty &&
          (number z .I64).live && fits prog false 64 inner.ret (number z .I64)) = true := by
        rw [seen,live,show fits prog false 64 inner.ret (number z .I64) = true from fit valid]
        rfl
      simp only [Calls.answer,put,nested,Calls.collect,bindOk,mustOk,pureOk,reqOk,
        prog,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.some.injEq]
      exact ⟨inner,rfl,([],haveResult z),rfl,(),enough,haveResult z,resume,rfl⟩
    change Calls.perform prog (put nested (haveResult z)) ret.kind = _
    simp only [Calls.perform,ret,put,nested,bindOk,mustOk,reqOk,read]
    exact ⟨inner,rfl,(),rfl,_,rfl,answer⟩
  exact wpNext (c := third) (b := budget) (n := 1) returning rfl act (typed valid) rfl

private theorem done (valid : Raw.Data.inRange .I64 z = true) :
    WP Raw.source prog outer obs budget 1 fourth (final z) w Q ↔
    Q last (final z) w (number z .I64) := by
  have finish : Calls.finish prog (final z) (number z .I64) = true := by
    change (true && (Calls.seen [] 0 (haveResult z).locals).isEmpty && (number z .I64).live &&
      (fits prog false 64 outer.ret (number z .I64) && true)) = true
    rw [seen,live,fit valid]
    rfl
  exact wpReturn (c := fourth) (b := budget) (n := 0) (f := outer) (m := final z)
    (adv := {}) returning rfl (by cbv) (typed valid) rfl finish

theorem nestedReturn :
    WP Raw.source prog outer obs budget 4 first start w Q ↔
    ∀ z, Raw.Data.inRange .I64 z = true →
      Q last (final z) (HostDispatch.charged .UnixSeconds w) (number z .I64) := by
  rw [callerEnter,hostAt]
  exact forall_congr' fun z => forall_congr' fun valid => (leave valid).trans (done valid)

/-- A continuation which assumes the provider never reports failure
    cannot be justified by a universal specification. -/
theorem mayFail : ¬ WP Raw.source prog outer obs budget 4 first start w
    (fun _ _ _ v => v ≠ number (-1) .I64) := by
  intro good
  exact nestedReturn.mp good (-1) (by decide) rfl

theorem ticks : ¬ WP Raw.source prog outer obs ⟨1,2⟩ 3 second nested w Q :=
  wpSpent rfl

theorem fuel : ¬ WP Raw.source prog outer obs budget 0 second nested w Q :=
  wpZero

private def shared := {nested with live := {nested.live with views := [0]}}

theorem sharedView : ¬ WP Raw.source prog outer obs budget 3 second shared w Q :=
  wpInvalid (x := code 2) (stack := []) (i := 0) (sp := span) (next := [ret])
    (k := call 2) rfl rfl rfl (by cbv)

private def denied := {prog with fns := [outer,{inner with effects := []},external]}

theorem activePermission : ¬ WP Raw.source denied outer obs budget 3 second nested w Q :=
  wpInvalid (x := code 2) (stack := []) (i := 0) (sp := span) (next := [ret])
    (k := call 2) rfl rfl rfl (by cbv)

private def malformed := {prog with fns := [outer,inner,{external with body := some [ret]}]}

theorem noFallback : ¬ WP Raw.source malformed outer obs budget 3 second nested w Q :=
  wpInvalid (x := code 2) (stack := []) (i := 0) (sp := span) (next := [ret])
    (k := call 2) rfl rfl rfl (by cbv)

#print axioms entry
#print axioms nestedReturn
#print axioms mayFail
#print axioms ticks
#print axioms fuel
#print axioms sharedView
#print axioms activePermission
#print axioms noFallback
end Makoto.S1.HostLive.Machine.Cases
