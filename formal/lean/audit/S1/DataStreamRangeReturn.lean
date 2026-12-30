import DataStreamRangePost

/-! Every input stream either returns an in-range number or encounters
    a resource cutoff. Sufficient resources imply a successful answer.
    The allocating driver has the same result or the same cutoff. -/
namespace Makoto.S1.Raw.Full.Calls.Series.Control.Ranges
open Schema Goal HostLive
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage (Drivers)
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText Ukehi
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5100000

def Delivered (width : IntTy) (lo hi : Int) (bs : List UInt8) (p : Schema.Program) (i : Nat)
    (input : Oracle) (b : Budget) (n : Nat) : Prop :=
  ∃ out, streamedEntry bs i [] b n input = .success out ∧
    Bounded width lo hi out.value ∧ Calls.Ensures p i [] b n out input

variable {p : Schema.Program} {i : Nat} {bs : List UInt8} {t : Packet}
    {width : IntTy} {lo hi : Int} {rounds : Nat}

theorem delivered (ok : total bs rounds width lo hi = some (p,i,t)) :
    p.entry = some i ∧ Generated.AllGoals p t ∧ Source.Packages p ∧
    ∀ input,
      (∀ b n, Delivered width lo hi bs p i input b n ∨ ∃ site ticks,
        streamedEntry bs i [] b n input = .rejected .limit site ticks) ∧
      (∃ depth steps, ∀ b : Budget, depth ≤ b.depth → steps ≤ b.steps →
        ∀ n, 10*b.steps+3 < n → Delivered width lo hi bs p i input b n) := by
  obtain ⟨run,main,f,code,index,body,args,pre,finite,ty,claim⟩ := entry ok
  have dec := (Control.read (verified run).1).1
  obtain ⟨_,_,⟨m,eqs⟩,goals,packages,_⟩ := certified run
  letI : Meaning := m
  have adm : Static.Admissible p f [] := by constructor <;> simp [args]
  have req : Requires p f [] := by simp [Requires,Within,pre]
  refine ⟨main,goals,packages,?_⟩
  intro input
  obtain ⟨safe,eventual⟩ := (packages m eqs).1 i f code [] input index body adm req
  have eq (b n) : streamedEntry bs i [] b n input = Calls.enter p i [] b n input := by
    rw [streamedEntry,dec]
  constructor
  · intro b n
    rcases safe b n with ⟨out,hit,post,ans⟩|⟨site,ticks,cut⟩
    · exact .inl ⟨out,(eq b n).trans hit,resultBound index ty claim post ans,ans⟩
    · exact .inr ⟨site,ticks,(eq b n).trans cut⟩
  obtain ⟨d,s,enough⟩ := eventual finite
  refine ⟨d,s,?_⟩
  intro b deep paid n fuel
  obtain ⟨out,hit,post,ans⟩ := enough b deep paid n fuel
  exact ⟨out,(eq b n).trans hit,resultBound index ty claim post ans,ans⟩

/-- The same answer or budget refusal, on the actual allocating byte
    driver for any observer, initial world, tape and allocation cursor. -/
theorem paired {obs : HostBox.Obs} (ok : total bs rounds width lo hi = some (p,i,t))
    (a : HostBox.Request obs) (main : a.fid = i) (args : a.args = []) :
    (∃ out, streamedEntry bs i [] a.budget a.fuel a.input = .success out ∧
      Bounded width lo hi out.value ∧ HostReserve.entry bs a = Series.image p a out) ∨
    ∃ site ticks, streamedEntry bs i [] a.budget a.fuel a.input = .rejected .limit site ticks ∧
      HostReserve.entry bs a = .rejected .limit site ticks := by
  have run := (entry ok).1
  obtain ⟨dec,pass,_⟩ := Control.read (verified run).1
  obtain ⟨ready,decl,_⟩ := Receipts.Regular.ready pass
  have agree : HostReserve.Bridge.Stream.run bs a =
      streamedEntry bs i [] a.budget a.fuel a.input := by
    rw [HostReserve.Bridge.Stream.run,main,args]
  have safe := ((delivered ok).2.2.2 a.input).1 a.budget a.fuel
  rcases safe with ⟨out,hit,answer,_⟩|⟨site,ticks,cut⟩
  · exact .inl ⟨out,hit,answer,
      HostReserve.Bridge.Stream.success dec ready.1.3 decl (agree.trans hit)⟩
  · exact .inr ⟨site,ticks,cut,
      HostReserve.Bridge.Stream.cut dec ready.1.3 decl (agree.trans cut)⟩

#print axioms delivered
#print axioms paired
end Makoto.S1.Raw.Full.Calls.Series.Control.Ranges
