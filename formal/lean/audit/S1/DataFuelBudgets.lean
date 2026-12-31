import DataFuelMore
import DataFuelTraceExact

/-! All budgets for the two Windows stream readers. Every success
    returns the exact specified byte and suffix. The displayed
    sufficient budget excludes refusals and is uniform in the input,
    host tape, initial world, allocation position and oracle. -/
namespace Makoto.S1.HostReserve.Bridge.Stream
open Schema Raw.Full Raw.Full.Goal HostLive HostBox
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5300000

def allBudgets (bytes : List UInt8) (p : Schema.Program)
    (input : Calls.Oracle) (answer : Raw.Full.Value) (suffix : Calls.Oracle) : Prop :=
  ∀ (b : Raw.Budget) (n : Nat) {obs : Obs} (o : Oracle) (next : Nat)
    (tape : Machine.Tape obs) (world : Effects.World),
    let a : HostBox.Request obs := ⟨6,[],b,n,o,next,tape,world,input⟩
    (∃ out, run bytes a = .success out ∧ out.value = answer ∧
      out.memory.input = suffix ∧ Calls.Ensures p 6 [] b n out input ∧
      HostReserve.entry bytes a = returned p a out) ∨
    (b.depth < 2 ∨ b.steps < 32 ∨ n < 128) ∧
      ∃ site ticks, run bytes a = .rejected .limit site ticks ∧
        HostReserve.entry bytes a = .rejected .limit site ticks

theorem uniform {bytes : List UInt8} {p : Schema.Program} {f : Func} {body : Raw.Block}
    {input suffix : Calls.Oracle} {answer : Raw.Full.Value}
    (read : Subset.readCore bytes = some p) (whole : ∀ [Meaning], agreement bytes p)
    (slot : p.fns[6]? = some f) (code : f.body = some body)
    (args : f.params = []) (req : f.requires = [])
    (test : reader bytes p input answer suffix) : allBudgets bytes p input answer suffix := by
  letI : Meaning := ⟨fun _ _ => .unit,fun _ _ => False⟩
  have good : Static.Admissible p f [] := by constructor <;> simp [args]
  have pre : Requires p f [] := by simp [Requires,Within,req]
  intro b n obs o next tape world a
  obtain ⟨out,ref,value,tail,_⟩ := test o next tape world
  simp only [run,Calls.streamedEntry,read] at ref
  rcases whole a f body slot code good pre with ⟨y,ran,_,safe,exactRun⟩|⟨site,ticks,cut,cut'⟩
  · refine .inl ⟨y,ran,?_,?_,safe,exactRun⟩
    · simp only [a,run,Calls.streamedEntry,read] at ran
      exact (Calls.More.unique ran ref).1.trans value
    · simp only [a,run,Calls.streamedEntry,read] at ran
      exact (Calls.More.unique ran ref).2.1.trans tail
  · refine .inr ⟨?_,site,ticks,cut,cut'⟩
    simp only [a,run,Calls.streamedEntry,read] at cut
    by_cases small : b.depth < 2 ∨ b.steps < 32 ∨ n < 128
    · exact small
    have deep : 2 ≤ b.depth := by omega
    have time : 32 ≤ b.steps := by omega
    have more := Calls.More.larger (u := b) (m := n) deep time (by omega) ref
    rw [cut] at more
    contradiction

theorem octetBudgets (input : Calls.Oracle) :
    allBudgets Cert.Octet.core Cert.Octet.program input (Cert.Octet.answer (input 0))
      (Calls.nextInput input) := by
  have read : Subset.readCore Cert.Octet.core = some Cert.Octet.program := by
    rw [Subset.readExact]
    exact Raw.decodeAll_iff.mpr ⟨256,Cert.Octet.decoded⟩
  exact uniform (f := Cert.Octet.reader) (body := Cert.Octet.reader.body.getD [])
    read @octetAll rfl rfl rfl rfl (octet input)

theorem pairBudgets (input : Calls.Oracle) :
    allBudgets PairRows.Reader.core PairRows.Reader.program input
      (PairRows.Reader.answer (input 0) (input 1)) (Calls.nextInput (Calls.nextInput input)) := by
  let f := PairRows.Reader.program.fns[6]'(by decide)
  exact uniform (f := f) (body := f.body.getD []) PairRows.Reader.read
    @pairAll rfl rfl rfl rfl (pair input)

#print axioms uniform
#print axioms octetBudgets
#print axioms pairBudgets
end Makoto.S1.HostReserve.Bridge.Stream
