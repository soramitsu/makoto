import HostTypedMixedTable

/-! The allocating engine's package rule excludes constructor transfers.
    Each admissible invocation returns or reports a resource limit. Under
    the totality bound the typed result is obtained unconditionally. -/
namespace Makoto.S1.Cooperative.Network.Typed.Mixed
open Schema Raw.Full Raw.Full.Goal HostLive
open HostLive.StaticFlow.CellStep Constructor Constructor.Entry
open HostReserve.VC (actual satisfies)
open HostReserve.VC.Bound (visiblePost)

set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 8192

def Direct [Meaning] (R : Property) (bs : List UInt8) (p : Schema.Program) : Prop :=
  Across p fun a f _ oracle tape allow =>
    Completed R bs p (actual a oracle tape) f ∨
      (allow = true ∧ Refused bs p (actual a oracle tape))

def Ordinary (R : Property) (bs : List UInt8) (p : Schema.Program) : Prop :=
  (∀ q, Raw.Represents bs q ↔ q = p) ∧ (∃ m, Goal.Follows p m) ∧
    ∀ m, Goal.Follows p m → @Direct m R bs p

variable {bs : List UInt8} {p : Schema.Program} {R : Property}
  {f : Func} {a : HostReserve.VC.Input} {obs : Machine.Obs} {allow : Bool}

theorem directCase [Meaning] (runs : Realizes R) (dec : Raw.decodeAll bs = some p)
    (index : p.fns[a.fid]? = some f)
    (proof : satisfies p a obs allow
      (visiblePost (HostReserve.VC.Package.promises a.args)))
    (o : HostBox.Oracle) (rs : Machine.Tape obs) :
    Completed R bs p (actual a o rs) f ∨
      (allow = true ∧ Refused bs p (actual a o rs)) := by
  obtain ⟨depth,g,c,t,slot,init,prep,all⟩ := proof
  cases Option.some.inj (index.symm.trans slot)
  have result := all o rs
  dsimp only at result
  have read : Dispatch.read bs (actual a o rs) = Dispatch.start p (actual a o rs) := by
    simp only [Dispatch.read,EchoLock.decodeExact,dec]
  cases run : HostReserve.enter p (actual a o rs) with
  | rejected why site ticks =>
    rw [run] at result
    obtain ⟨rfl,rfl⟩ := result
    refine .inr ⟨rfl,site,ticks,read.trans (Dispatch.givenUp run (by decide)),run,?_⟩
    rw [HostReserve.entry,dec]
    exact run
  | success out =>
    rw [run] at result
    obtain ⟨valid,post,inventory⟩ := result
    refine .inl ⟨out,read.trans (Dispatch.returned run),run,?_,runs run,
      ⟨c,t,⟨depth,index,init,prep⟩,valid,inventory⟩,post⟩
    rw [HostReserve.entry,dec]
    exact run

theorem direct [Meaning] (runs : Realizes R) (dec : Raw.decodeAll bs = some p)
    (ok : ∀ next, HostReserve.VC.Package.Correct p next) : Direct R bs p := by
  intro next i f code idx body args good pre input
  obtain ⟨safe,total⟩ := ok next i f code idx body args good pre input
  constructor
  · intro b obs w fuel o rs
    by_cases depth : b.depth = 0
    · exact .inr ⟨rfl,zero dec depth⟩
    exact directCase runs dec idx ((safe b (Nat.pos_of_ne_zero depth) obs w).1 fuel) o rs
  intro must
  obtain ⟨d,s,finish⟩ := total must
  refine ⟨d+1,s,?_⟩
  intro b deep long obs w fuel room o rs
  exact directCase runs dec idx ((finish b (by omega) (by omega) long obs w).2 rfl fuel room) o rs

theorem package (runs : Realizes R) (dec : Raw.decodeAll bs = some p)
    (ok : HostReserve.VC.Package.Certified bs p) : Ordinary R bs p := by
  refine ⟨ok.1,ok.2.1,?_⟩
  intro m eqs
  letI : Meaning := m
  exact direct runs dec fun next => ((ok.2.2 m eqs).2 next).2

theorem windows {route : WindowsContracts.Route} (runs : Realizes R)
    (ok : WindowsContracts.verify bs route = some p) : Ordinary R bs p := by
  have dec := (WindowsContracts.decoded ok).1
  refine ⟨Raw.uniqueAt dec,WindowsContracts.modeled ok,?_⟩
  intro m eqs
  letI : Meaning := m
  exact direct runs dec fun next => HostReserve.VC.Package.equivalent.mp
    (WindowsContracts.goals eqs ok next)

#print axioms directCase
#print axioms direct
#print axioms package
#print axioms windows
end Makoto.S1.Cooperative.Network.Typed.Mixed
