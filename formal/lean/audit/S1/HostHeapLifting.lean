import HostHeapDeclarations
import HostConditionCases

/-! Reuse the original proof and original program, even when the
    allocator declarations are present. Only a forward implication
    is valid here. A new allocator may accept more programs. -/
namespace Makoto.S1.HostReserve.Bridge
open Schema Raw.Full HostLive HostBox
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000

variable {obs : Obs} {p : Schema.Program} {limit : Bool} {a : VC.Input}
  {post : Machine.VC.Contract} {bs : List UInt8}

theorem extendEntry (ok : declarations p = true)
    (proof : Machine.VC.conditions p a.fid a.args a.input obs a.world a.budget a.fuel limit post) :
    VC.conditions p a obs limit (unchanged a post) := by
  obtain ⟨_,f,c,store,idx,start,prepared,_⟩ := Machine.VC.functionIff.mp proof
  refine ⟨proof.1,f,c,store,idx,start,prepared,?_⟩
  have gen := proof.2
  have first : Machine.VC.initial p a.fid a.args = some (f,c,store) := by
    simp [Machine.VC.initial,idx,start,prepared]
  have eq : unchanged a post p f =
      keep (VC.boot a f store).next (VC.boot a f store).stock (post p f) := by
    funext z t v
    simp [unchanged,prepared,VC.boot]
  rw [first] at gen
  rw [eq]
  exact extendConditions ok gen

theorem extendTable [Raw.Full.Goal.Meaning] (next : Nat) (ok : declarations p = true)
    (proof : Machine.VC.Finite.settled Machine.VC.conditions p) :
    Machine.VC.Finite.settled (judge VC.satisfies next) p := by
  intro i f code idx body args good pre
  obtain ⟨safe,returns⟩ := proof i f code idx body args good pre
  constructor
  · intro input obs w b depth n
    apply VC.functionIff.mp
    apply extendEntry ok
    exact safe input obs w b depth n
  · intro finite input
    obtain ⟨depth,steps,run⟩ := returns finite input
    refine ⟨depth,steps,fun b pos room time n fuel obs w => ?_⟩
    apply VC.functionIff.mp
    apply extendEntry ok
    exact run b pos room time n fuel obs w

def ready (bs : List UInt8) := (GateRaw.Release.decode bs).any declarations

def checked (bs : List UInt8) (a : VC.Input) (obs : Obs) (limit : Bool)
    (post : Machine.VC.Contract) : Prop :=
  ∃ p, (∀ q, Raw.Represents bs q ↔ q = p) ∧ VC.satisfies p a obs limit (unchanged a post)

theorem liftBytes (decl : ready bs = true)
    (proof : Machine.VC.fromBytes bs a.fid a.args a.input obs a.world a.budget a.fuel limit post) :
    checked bs a obs limit post := by
  obtain ⟨p,read,gen⟩ := proof
  have dec : GateRaw.Release.decode bs = Raw.decodeAll bs := by
    simp only [GateRaw.Release.decode,Raw.decodeAll,Raw.decodeAt,Raw.packQuickEq]
  rw [ready,dec,read] at decl
  exact ⟨p,VC.fromBytes read (extendEntry decl gen)⟩

theorem gate (decl : ready bs = true) (ok : GateRaw.Entry.verify bs = true)
    (obs : Obs) (w : Effects.World) (steps fuel next : Nat) :
    checked bs ⟨6,[],⟨steps,3⟩,fuel,next,w,Calls.noInput⟩ obs true (Machine.VC.gatePost w) :=
  liftBytes decl (Machine.VC.gate ok obs w steps fuel).1

open HostPrefix HostPrefix.Specification HostBuffers

theorem prefixCall (decl : ready bs = true) (ok : Specification.checkBytes bs = true)
    {key message domain out : Host.Bytes} (legal : Legal key message domain out)
    (enough : 3 ≤ Seq.len (integers message))
    (obs : Obs) (w : Effects.World) (next : Nat) :
    checked bs ⟨7,values key message domain out,HostPrefix.budget,2,next,w,Calls.noInput⟩ obs false
      (Machine.VC.prefixPost key message domain out w) :=
  liftBytes decl (Machine.VC.prefixCall ok legal enough obs w)

#print axioms gate
#print axioms prefixCall
#print axioms extendTable
end Makoto.S1.HostReserve.Bridge
