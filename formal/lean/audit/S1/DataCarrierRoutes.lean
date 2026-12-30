import DataCarrierRelease
import HostMixedPrintedRelease

/-! The package name is only a hint. Every applicable library proof must
    check the entire input again. Without one, solve all rows in the original packet. -/
namespace Makoto.S1.Raw.Full.Goal.Carriers.Live
open Schema
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5500000

open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage (Drivers)
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText Ukehi
open Coverage.Transcript.Startup
open Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open Passage.Frontier.ListenerSteps.Balance.WindowsPair
open WindowsMeaning
open NativeProof EvidenceReplay Generated

variable {bs xf yf prelude : Bytes} {xs ys : List Bytes} {p : Schema.Program}
    {depth budget slice n fid : Nat} {t : Packet} {ids : List Nat}
    {x y : Ofuda.Files.Ledger} {r : WindowsMeaning.Table}

open Coverage.Transcript

def hint : String → Option Coverage.Transcript.Route
  | "gate" => some (.ordinary .gate)
  | "files" => some (.ordinary .files)
  | "tls" => some (.ordinary .tls)
  | "crypto" => some (.ordinary .crypto)
  | "pair" => some (.ordinary (.arrays PairRows.rows))
  | "fill" => some (.ordinary (.arrays ArrayRecipe.Fill.rows))
  | "mask" => some (.ordinary (.defined .mask))
  | "workspace" => some (.ordinary (.defined .workspace))
  | "search" => some (.ordinary (.defined .search))
  | "ledger" => some (.ordinary (.defined .ledger))
  | "codec" => some (.ordinary (.defined .codec))
  | "divrem" => some (.ordinary (.defined .divrem))
  | "echo" => some .parent
  | "octet" => some (.ordinary .octet)
  | _ => none

def attempt (bs : Bytes) (a : Coverage.Transcript.Route) : Bool :=
  QuestionText.allowed a && (Coverage.Transcript.release bs a).isSome

theorem orderedBy {a : Coverage.Transcript.Route}
    (same : ∀ q, Raw.Represents bs q ↔ q = p) (gen : ServiceRows.generate p = some t)
    (ok : attempt bs a = true) : Discharged.Valid p t := by
  obtain ⟨allowed,existsP⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨q,read⟩ := Option.isSome_iff_exists.mp existsP
  cases (same q).mp (Raw.represents (Coverage.Transcript.inspect read).1)
  cases a with
  | ordinary z => exact (Discharged.fromRelease
      (Discharged.bytes.mpr ⟨allowed,read,gen⟩)).1
  | parent =>
    obtain ⟨_,proof⟩ := ServiceRows.proved (kind := .echo) read
    cases Option.some.inj (proof.generated.symm.trans gen)
    exact proof.valid

def clears (s : Method) (bs : Bytes) (p : Schema.Program) (t : Packet) : Bool :=
  (hint p.package).any (attempt bs) || (work s p t).isEmpty

theorem provedFromCore {s : Method}
    (read : program bs depth budget n = some (p,t,ids,fid,r))
    (ok : clears s bs p t = true) : Complete p t := by
  rcases Bool.or_eq_true_iff.mp ok with rule | solvedAll
  · obtain ⟨same,_,gen,_⟩ := programSource read
    cases h : hint p.package with
    | none => simp [h] at rule
    | some a =>
      have pass : attempt bs a = true := by simpa [h] using rule
      apply (completeIff (programIff.mp read).2.1).mpr
      intro m eqs _ mem
      letI : Meaning := m
      exact publicValid (orderedBy same gen pass m eqs) mem
  exact closed (List.isEmpty_iff.mp solvedAll)

#print axioms orderedBy
#print axioms provedFromCore
end Makoto.S1.Raw.Full.Goal.Carriers.Live
