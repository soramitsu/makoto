import LocalLookupPlan

/-!
Connect observations at both lookups to the same call, header, reply,
limits and computed descriptor path. The caller side supplies the
decision flags here. The generated side supplies a second measurement.
-/
namespace NativeProof.LocalCallTrace
open LocalCaller (Observation plan lookup)
open LocalLookupPlan (states bounds)
open TableReplay (inputs reports Input)
open PlainDecision (recorded result casesBefore)
open PlainTrace (Frame)
open HeaderTrace (Capture)
open LocalControl (Guards Output)
open LocalCapacity (Probe)
open LocalPorts (Samples)

variable {table : Nat} {calls : ArenaTrace.Groups} {stop : List Arena.Event}
  {fs : List Frame} {cs : List Capture} {ts : TransferOrigin.Stream}
  {ls : List Samples} {gs : List Guards} {releases : List (List LocalDrop.Free)}
  {tests : List (List Probe)} {os : List Observation}

theorem header (ok : HeaderTrace.Verified table calls fs ts cs)
    {n : Nat} {o : Observation} {f : Frame} (here : plan[n]? = some o)
    (frame : fs[n]? = some f) :
    f.selected.addr = table + o.slot * 24 ∧ f.selected.len = o.len ∧ f.selected.cap = o.cap := by
  have eq := LocalLookupPlan.schedule.2.2.2.2.1
  have idx := congrArg (fun xs => xs[n]?) eq.symm
  simp only [List.getElem?_map, here, Option.map_some, Option.map_eq_some_iff] at idx
  obtain ⟨e, edit, same⟩ := idx
  obtain ⟨_, _, g, _, _, _, _, h, _, _, m, _⟩ := ok n e edit
  have equal := Option.some.inj (h.symm.trans frame)
  subst g
  obtain ⟨_, _, _, _, _, addr, _, len, cap, _⟩ := m
  simp only [Prod.mk.injEq] at same
  rw [addr, len, cap, same.1, same.2.1, same.2.2]
  exact ⟨rfl,rfl,rfl⟩

theorem last (i : Input) (o : Observation) (out : Output)
    (ran : LocalBranch.execute (o.flags i) = some out) :
    out.guards.getLast? = some (11, if o.hit then 1 else 0) := by
  rw [LocalBranch.complete] at ran
  split at ran
  · cases ran
    cases op : i.value.isSome <;> cases found : o.hit <;>
      simp [LocalBranch.expected, LocalBranch.guards, LocalBranch.decision, Observation.flags, op, found]
  · contradiction

def Verified (table : Nat) (fs : List Frame) (cs : List Capture) (ts : TransferOrigin.Stream)
    (ls : List Samples) (gs : List Guards) (tests : List (List Probe)) (os : List Observation) :=
  os.length = 35 ∧ ∀ n : Nat, n < 35 →
    ∃ t i ops xs c, ∃ f : Frame, ∃ o : Observation, ∃ out : Output,
      states[n]? = some t ∧ inputs[n]? = some i ∧ ts[n]? = some ops ∧ ls[n]? = some xs ∧
      cs[n]? = some c ∧ fs[n]? = some f ∧ os[n]? = some o ∧ lookup t i = o ∧
      f.selected.addr = table + o.slot * 24 ∧ f.selected.len = o.len ∧ f.selected.cap = o.cap ∧
      result (recorded f) = some o.index ∧ LocalFlags.read i f c = some (o.flags i) ∧
      reports[n]?.map TableReplay.Report.requests = some o.requests ∧
      LocalBranch.execute (o.flags i) = some out ∧ gs[n]? = some out.guards ∧
      out.guards.getLast? = some (11, if o.hit then 1 else 0) ∧
      tests[n]? = some (bounds o i ++ (LocalDrop.vectors xs).map LocalCapacity.sample) ∧
      (∀ p ∈ bounds o i, LocalLimits.Safe p) ∧
      LocalCode.run (LocalPorts.value xs ops) [] out.path = some (xs.map LocalAssign.observed)

theorem verify
    (scans : (fs.map recorded).map result = casesBefore.map (fun x => SearchC.locate x.1 x.2))
    (headers : HeaderTrace.Verified table calls fs ts cs)
    (replayed : LocalSelection.Verified fs cs ts ls gs)
    (limited : LocalLimits.Verified calls stop ls releases tests)
    (matchesPlan : os = plan) : Verified table fs cs ts ls gs tests os := by
  subst os
  refine ⟨LocalLookupPlan.counts.1, ?_⟩
  intro n lt
  obtain ⟨ops,i,f,c,xs,_,out,atOps,data,frame,cap,samples,_,ran,seen,_,_,words⟩ := replayed.2.2 n lt
  obtain ⟨t,old,here⟩ := LocalLookupPlan.earlier data
  let o := lookup t i
  obtain ⟨index,flags,conditions,requests⟩ := LocalLookupPlan.derived data here
  obtain ⟨j,g,other,arg,fr,hd,read⟩ := LocalFlags.verify scans headers n _ flags
  have eq1 := Option.some.inj (arg.symm.trans data)
  have eq2 := Option.some.inj (fr.symm.trans frame)
  have eq3 := Option.some.inj (hd.symm.trans cap)
  subst j g other
  rw [read, Option.bind_some] at ran
  have first := scans.trans (PlainDecision.decisions.2.symm.trans PlainDecision.decisions.1)
  have answer := congrArg (fun ys => ys[n]?) first
  simp only [List.getElem?_map, frame, index, Option.map_some, Option.some.injEq] at answer
  obtain ⟨addr,len,size⟩ := header headers here frame
  have valid : n < LocalPlan.plan.length := by rwa [LocalPlan.totals.1]
  obtain ⟨ps,ys,_,bound,shared,_,probes,safe,_⟩ :=
    limited.each n _ (List.getElem?_eq_getElem valid)
  have eq4 := Option.some.inj (bound.symm.trans conditions)
  have eq5 := Option.some.inj (shared.symm.trans samples)
  subst ps ys
  exact ⟨t,i,ops,xs,c,f,o,out,old,data,atOps,samples,cap,frame,here,rfl,addr,len,size,
    answer,read,requests,ran,seen,last i o out ran,probes,safe,words⟩

run_cmd do
  checkNativeProofAxioms ``header
  checkNativeProofAxioms ``last
  checkNativeProofAxioms ``verify

end NativeProof.LocalCallTrace
