import WindowsSourceQualified

/-! Each pair of witness positions corresponds to a regenerated
    public claim and conversely. A list binder has an inhabitant and
    validity in the full domain, including arbitrary typed lists. -/
namespace Makoto.S1.WindowsSource
open Schema Raw.Full Raw.Full.Goal
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText Ukehi
open Coverage.Transcript.Startup
open Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open Passage.Frontier.ListenerSteps.Balance
open WindowsPair WindowsMeaning Carriers Carriers.Live
open NativeProof EvidenceReplay
open Erased.Interleaved.Table.Compound.Recursive
open HostReserve.Projected
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

variable {bs : List UInt8} {p : Schema.Program} {t : Packet} {ids : List Nat} {fid : Nat}
    {r : WindowsMeaning.Table}

open Generated CoreVC.Native
variable {xf yf prelude : Bytes} {xs ys : List Bytes} {x y : Ofuda.Files.Ledger}

local notation "passed" => qualify bs xf xs yf ys prelude = some (p,t,ids,x,y,fid,r)

def Joint (p : Schema.Program) (x y : Ofuda.Files.Ledger)
    (xs ys : List Bytes) (i : Nat) (g : Ukehi.Claim) :=
  (∃ l s a b ca cb, x.header.entries[i]? = some l ∧ y.header.entries[i]? = some s ∧
    Ofuda.publicEntry s = Ofuda.publicEntry l ∧
    xs[i]? = some a ∧ ys[i]? = some b ∧
    SHA256.tagged "evidence" a = some l.evidence ∧ SHA256.tagged "evidence" b = some s.evidence ∧
    EvidenceRead.read a = some ca ∧ EvidenceRead.read b = some cb ∧
    EvidenceWire.canonical ca = some a ∧ EvidenceWire.canonical cb = some b ∧
    ca.toExpected = x.header.ask l ∧ cb.toExpected = y.header.ask s ∧
    replayClaim p x.header.profile x.header.base a g = true ∧
    replayClaim p y.header.profile y.header.base b g = true) ∧
  Supplied p (variables g) ∧ ∀ m, Follows p m → TrueFor m p g

theorem atSource (ok : passed) {i : Nat} {g : Ukehi.Claim} (pos : (published t)[i]? = some g) :
    Joint p x y xs ys i g := by
  have run := (releaseIff.mp (checkedReleaseIff.mp (qualified.mp ok).1).1).1
  obtain ⟨u,v,a,b,ca,cb,l,s,eq,f,h,one,two,d,e,c,k,tx,ty,px,py,_⟩ :=
    boundPosition (readGoals run).1 pos
  have programRead := (translation.mp (archive (eachTarget ok).1).1).1
  have scope := (programIff.mp programRead).1
  obtain ⟨_,_,_,_,inputs,_⟩ := framedSource scope
  have supplied := inputs g (List.mem_append_left _ (List.mem_of_getElem? pos))
  exact ⟨⟨u,v,a,b,ca,cb,l,s,eq,f,h,one,two,d,e,c,k,tx,ty,px,py⟩,supplied,
    fun m law => (pairedCorrect ok).2.2.2.2.2.2.1 m law _ (List.mem_of_getElem? pos)⟩

theorem atWitness (ok : passed) (i : Nat) :
    (i < xs.length ∨ i < ys.length) ↔
      ∃ g, (published t)[i]? = some g ∧ Joint p x y xs ys i g := by
  obtain ⟨_,_,a,b,_⟩ := pairedCorrect ok
  rw [a,b,or_self]
  constructor
  · intro lt
    exact ⟨_,List.getElem?_eq_getElem lt,atSource ok (List.getElem?_eq_getElem lt)⟩
  rintro ⟨_,pos,_⟩
  exact (List.getElem?_eq_some_iff.mp pos).choose

#print axioms atSource
#print axioms atWitness
end Makoto.S1.WindowsSource
