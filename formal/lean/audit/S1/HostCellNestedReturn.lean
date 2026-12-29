import HostCellCompleteReport

/-! Return bookkeeping for send_all. Standalone and nested calls
    start from the same local store and share the same view of the
    byte buffer. Extracting the mutable report leaves no owned or
    retired identities behind in the sender. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Nested
open Schema Raw Full Goal HostReserve.VC.Package.Echo.Parent
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

abbrev SenderOut := Full.Answer Raw.Window (Machine.Memory emptyObs) Full.Value

def senderStore (g : Func) (fd : Int) (xs : List Int) (k : Nat) : Store :=
  let vs := EchoSend.args fd xs k
  ⟨vs ++ List.replicate (g.locals.length - vs.length) empty,[],[]⟩

structure Sent (p : Schema.Program) (z : Worker.IOState emptyObs) (sent : Nat)
    (v : Full.Value) (out : SenderOut) : Prop where
  world : z = ⟨out.memory.world,out.memory.tape⟩
  value : out.value = number sent .Usize
  live : v.live = true
  free : v.owners = []
  slot : out.memory.calls.live.store.locals[3]? = some v
  collect : Calls.collect [1] [(3,some ⟨26,[]⟩)] out.memory.calls.live.store =
    some ([(some ⟨26,[]⟩,v)],EchoReceive.put out.memory.calls.live.store 3 empty)
  retired : out.memory.calls.live.store.retired = []
  clear : Calls.seen [1] 0 (EchoReceive.put out.memory.calls.live.store 3 empty).locals = []
  fid : out.memory.calls.live.fid = 5
  views : out.memory.calls.live.views = [1]
  back : out.memory.calls.live.back = [(3,some ⟨3,[]⟩)]
  saved : out.memory.calls.saved = []
  finish : Calls.finish p out.memory.calls out.value = true

variable {p : Schema.Program} {g : Func} {fd : Int} {xs : List Int} {k fuel sent : Nat}
    {w z : Worker.IOState emptyObs} {c : Raw.Config Raw.Window} {b : Raw.Budget}
    {base : Meaning} {input : Calls.Oracle} {s : Store} {out : SenderOut} {v : Full.Value}

theorem senderSlots (ok : EchoFrameCall.sendOK p g = true) :
    Calls.viewsOf g = [1] ∧ Calls.loansOf g = [(3,some ⟨3,[]⟩)] := by
  simp only [EchoFrameCall.sendOK,Bool.and_eq_true,decide_eq_true_eq] at ok
  simp only [Calls.viewsOf,Calls.loansOf,Calls.mutsOf,ok.2]
  exact ⟨rfl,rfl⟩

theorem initialBooks (ok : EchoFrameCall.sendOK p g = true)
    (prepared : Calls.prepare p g (EchoSend.args fd xs k) = some s)
    (input : Calls.Oracle) (b : Raw.Budget) : Calls.engine.books (Calls.boot g 5 s b input) = [] := by
  rw [(Calls.bootFirst prepared).1,(senderSlots ok).1]
  simp [Calls.seen,EchoSend.args,EchoFrameCall.freshFree]

theorem senderRetired (ok : EchoFrameCall.sendOK p g = true)
    (prepared : Calls.prepare p g (EchoSend.args fd xs k) = some s)
    (correct : Full.Correct Raw.machine (Machine.engine emptyObs) p g b c
      ⟨Calls.boot g 5 s b input,w.world,w.tape⟩ out) :
    out.memory.calls.live.store.retired = [] := by
  have conserved := correct.2.2.2.1.2.2.1
  change (out.value.owners ++ Calls.engine.books out.memory.calls).Perm
    (Calls.engine.books (Calls.boot g 5 s b input)) at conserved
  rw [initialBooks ok prepared] at conserved
  have cleared := List.Perm.eq_nil conserved
  simp only [Engine.books,Calls.engine,Calls.State.acts,List.flatMap_cons,List.append_eq_nil_iff] at cleared
  exact cleared.2.1.1

theorem clearReport (unused : Calls.seen [1,3] 0 s.locals = []) :
    Calls.seen [1] 0 (EchoReceive.put s 3 empty).locals = [] := by
  apply Calls.seenNone
  intro i x atSlot nonshared
  by_cases report : i = 3
  · subst i
    have inside : 3 < s.locals.length := by
      simpa [EchoReceive.put] using (List.getElem?_eq_some_iff.mp atSlot).choose
    simp only [EchoReceive.put,List.getElem?_set_self inside,Option.some.injEq] at atSlot
    exact atSlot ▸ EchoFrameCall.holeFree
  rw [EchoReceive.putOther (Ne.symm report)] at atSlot
  have one := List.flatMap_eq_nil_iff.mp unused (x,i) (List.mk_mem_zipIdx_iff_getElem?.mpr atSlot)
  simp only [Nat.zero_add,List.mem_singleton] at nonshared
  change (if [1,3].contains i then [] else x.owners) = [] at one
  simpa [report,nonshared] using one

theorem senderReturn (ok : EchoFrameCall.sendOK p g = true)
    (prog : Worker.Progress p g fd base emptyObs input b fuel w xs k z sent v) :
    ∃ c out, Raw.beginAt Raw.machine p 5 = some c ∧
      Calls.prepare p g (EchoSend.args fd xs k) = some (senderStore g fd xs k) ∧
      drive Raw.machine (Machine.engine emptyObs) p g b fuel c
        ⟨Calls.boot g 5 (senderStore g fd xs k) b input,w.world,w.tape⟩ = .success out ∧
      Sent p z sent v out := by
  obtain ⟨c,t,out,entry,prep,run,correct,world,value,_,live,free,slot,collect,_⟩ := prog
  have fixed : t = senderStore g fd xs k := (Calls.prepared prep).1
  subst t
  have retired := senderRetired (w := w) ok prep correct
  obtain ⟨same,finish⟩ := ReturnSlots.slotsPreserved run
  change ReturnSlots.slots out.memory.calls = some (5,Calls.viewsOf g,Calls.loansOf g) at same
  rw [(senderSlots ok).1,(senderSlots ok).2] at same
  have parts := finish
  simp only [Calls.finish,Bool.and_eq_true,List.isEmpty_iff] at parts
  obtain ⟨⟨⟨alone,clear⟩,_⟩,_⟩ := parts
  simp only [ReturnSlots.slots,Calls.State.bottom,Calls.State.tags,Calls.State.acts,alone,
    List.map_cons,List.map_nil,List.getLast?_singleton,Option.map_some,Calls.tag,
    Option.some.injEq,Prod.mk.injEq] at same
  rw [same.2.1,same.2.2] at clear
  exact ⟨c,out,entry,prep,run,world,value,live,free,slot,collect,retired,clearReport clear,
    same.1,same.2.1,same.2.2,alone,finish⟩

#print axioms senderSlots
#print axioms initialBooks
#print axioms senderRetired
#print axioms clearReport
#print axioms senderReturn
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Nested
