import DataFuelTraceEntry
import DataFuelPairComplete
import DataFuelExact

/-! A package check gives exact trace agreement on every legal
    entry. For the two Windows readers the result byte and unused
    stream are known with no precondition on the stream. -/
namespace Makoto.S1.HostReserve.Bridge.Stream
open Schema Raw.Full Raw.Full.Goal HostLive HostBox
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5200000

variable {p : Schema.Program} {bytes : List UInt8}

def returned {obs : Obs} (p : Schema.Program) (a : HostBox.Request obs) (out : Calls.Good) :
    HostBox.Result obs := .success
      ⟨out.state,memory p a out.memory,out.value,out.choices,out.history.map (memory p a)⟩

def agreement [Meaning] (bytes : List UInt8) (p : Schema.Program) : Prop :=
  ∀ {obs : Obs} (a : HostBox.Request obs) (f : Func) (code : Raw.Block),
    p.fns[a.fid]? = some f → f.body = some code →
    Static.Admissible p f a.args → Requires p f a.args →
    (∃ out, run bytes a = .success out ∧
      Promises p f a.args out.memory.live.store out.value ∧
      Calls.Ensures p a.fid a.args a.budget a.fuel out a.input ∧
      HostReserve.entry bytes a = returned p a out) ∨
    ∃ site ticks, run bytes a = .rejected .limit site ticks ∧
      HostReserve.entry bytes a = .rejected .limit site ticks

theorem verified [Meaning] {α : Type} {route : Package.Replay α} {rows : List (List α)} {k : Nat}
    (passed : Package.verifyAt route k bytes rows = some p)
    (decl : Machine.VC.NoHostBodies p = true) (alloc : declarations p = true) :
    agreement bytes p := by
  have read : Subset.readCore bytes = some p := by
    simp only [Package.verifyAt,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at passed
    obtain ⟨_,loaded,_,_,rfl⟩ := passed
    rw [Subset.readExact]
    exact Raw.decodeAll_iff.mpr ⟨_,loaded⟩
  intro obs a f code index body good pre
  rcases (Calls.verifiedRuns passed index body good pre a.input).1 a.budget a.fuel with
    ⟨out,ran,post,safe⟩|⟨site,ticks,short⟩
  · exact .inl ⟨out,ran,post,safe,success (a := a) read decl alloc ran⟩
  · exact .inr ⟨site,ticks,short,cut (a := a) read decl alloc short⟩

theorem octetAll [Meaning] : agreement Cert.Octet.core Cert.Octet.program :=
  verified Cert.Octet.packageAccepted rfl rfl

theorem pairAll [Meaning] : agreement PairRows.Reader.core PairRows.Reader.program :=
  verified PairRows.Reader.packageAccepted PairRows.Reader.hosts PairRows.Reader.alloc

def reader (bytes : List UInt8) (p : Schema.Program)
    (input : Calls.Oracle) (answer : Raw.Full.Value) (suffix : Calls.Oracle) : Prop :=
  ∀ {obs : Obs} (o : Oracle) (next : Nat) (tape : Machine.Tape obs) (world : Effects.World),
    let a : HostBox.Request obs := ⟨6,[],⟨32,2⟩,128,o,next,tape,world,input⟩
    ∃ out, run bytes a = .success out ∧ out.value = answer ∧
      out.memory.input = suffix ∧ HostReserve.entry bytes a = returned p a out

theorem octet (input : Calls.Oracle) :
    reader Cert.Octet.core Cert.Octet.program input (Cert.Octet.answer (input 0))
      (Calls.nextInput input) := by
  have read : Subset.readCore Cert.Octet.core = some Cert.Octet.program := by
    rw [Subset.readExact]
    exact Raw.decodeAll_iff.mpr ⟨256,Cert.Octet.decoded⟩
  obtain ⟨out,ran,value,suffix⟩ := Cert.Octet.readerExact input
  intro obs o next tape world a
  exact ⟨out,ran,value,suffix,success (a := a) read rfl rfl ran⟩

theorem pair (input : Calls.Oracle) :
    reader PairRows.Reader.core PairRows.Reader.program input
      (PairRows.Reader.answer (input 0) (input 1)) (Calls.nextInput (Calls.nextInput input)) := by
  obtain ⟨out,ran,value,suffix,_⟩ := PairRows.Reader.readerExact input
  intro obs o next tape world a
  exact ⟨out,ran,value,suffix,success (a := a) PairRows.Reader.read
    PairRows.Reader.hosts PairRows.Reader.alloc ran⟩

#print axioms verified
#print axioms octetAll
#print axioms pairAll
#print axioms octet
#print axioms pair
end Makoto.S1.HostReserve.Bridge.Stream
