import ChainRows
import EnableRows
import ObservationRows

/-! From a decoder entry through feature checks, length selection,
operand formation, the architectural enable decision and the selected
execution effect, including the pending-exception branch. -/
namespace NiuePay.InnerSelected
open OperandMachine InnerChain InnerJoin InnerPaths InnerEffects InnerObserve ExecutionOperands
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
noncomputable section

def controls (b : Boot) (c : Bool) (x : InnerEnable.Input) : InnerEnable.Input :=
  {x with sve := query b c ⟨81,by decide⟩, sme := query b c ⟨233,by decide⟩,
          sel2 := query b c ⟨117,by decide⟩, vhe := query b c ⟨54,by decide⟩}

theorem same_controls (b : Boot) (x : InnerEnable.Input) :
    controls b true x = controls b false x := by simp [controls,query_eq]

def lengthsAt (x : InnerEnable.Input) (svl nsvl : Int) : Lengths :=
  ⟨x.sme, x.sm, svl, nsvl⟩

def branch (g : Family64) (b : Boot) (m : Machine State) (r : Registers)
    (x : InnerEnable.Input) (svl nsvl : Int) (s : Store State) (c : Bool) :=
  enter (configure m table b c) (decoder g.index) (bodyAt g.index) r
    (lengthsAt (controls b c x) svl nsvl) c s

theorem available (b : Boot) (m : Machine State) (s : Store State) (x : InnerEnable.Input)
    (svl nsvl : Int) :
    ready (configure m table b false) s (lengthsAt (controls b false x) svl nsvl) =
    ((controls b false x).sme || (controls b false x).sve) := by
  unfold ready
  rw [sve,ExecutionWrites.bit_test]
  simp [controls,lengthsAt,query,FeatureBank.sail,Bool.or_comm]

theorem unavailable (g : Family64) (member : g ∈ groups) (b : Boot)
    (m : Machine State) (r : Registers) (x : InnerEnable.Input)
    (svl nsvl : Int) (s : Store State)
    (absent : ((controls b false x).sme || (controls b false x).sve) = false)
    (c : Bool) : branch g b m r x svl nsvl s c =
    (s,.exception (.error "Undefined" "" g.span)) := by
  have no := (available b m s x svl nsvl).trans absent
  unfold branch
  cases c
  · exact disabled _ _ (InnerChain.every g member) _ _ _ no _
  · rw [configured,same_controls]
    exact disabled _ _ (InnerChain.every g member) _ _ _ no _

/-- The only exception-entry parameter is a transfer on a concrete
architectural request. No matching-site, matching-path or precomputed
handler-result hypothesis is needed. -/
theorem enabled {ε : Type} (g : Family64) (member : g ∈ groups) (b : Boot)
    (m : Machine State) (r : Registers) (x : InnerEnable.Input)
    (svl nsvl : Int) (s : Store State) (entry : InnerEnable.Transfer ε)
    (present : ((controls b false x).sme || (controls b false x).sve) = true)
    (vl : Nat) (legal : vl ∈ lengths)
    (current : lengthOf (lengthsAt (controls b false x) svl nsvl) = (vl : Int))
    (left right : Nat → Nat) :
    ∃ (site : Site) (ops : List InnerReturns.Op) (after : Outcome (InnerEnable.Fault ε)),
      let a := decode site r.word.toNat vl
      site ∈ sites ∧ site.decoder = g.name ∧ site.target = g.target ∧
      site.ordinal = g.offset.val + site.call ∧ g.tails[site.call]? = some ops ∧
      (∀ c, branch g b m r x svl nsvl s c = (s,.out (.call site.call))) ∧
      Fixed.rows[site.row]? = some (schema site) ∧
      sailCall r.word.toNat (fun _ => ()) 0 (schema site) = parameters site.source a ∧
      cCall r.word.toNat (fun _ => ()) 0 (schema site) = some (parameters site.source a) ∧
      InnerEnable.execute false (controls b false x) entry s.state site r.word.toNat vl left = some after ∧
      InnerEnable.execute true (controls b true x) entry s.state site r.word.toNat vl right = some after ∧
      emittedReturn ops after = (trapped after,after) := by
  have yes := (available b m s x svl nsvl).trans present
  obtain ⟨mid,access⟩ := InnerEnable.enabled (controls b false x) entry s.state present
  obtain ⟨site,ops,after,mem,k,t,ord,tail,hit,slots,sa,ca,ss,cc,ret⟩ :=
    InnerChain.execute _ _ (InnerChain.every g member) r _ s yes vl legal current left right mid
  refine ⟨site,ops,after,mem,k,t,ord,tail,?_,slots,sa,ca,?_,?_,ret⟩
  · intro c
    unfold branch
    cases c
    · exact hit false
    · rw [configured,same_controls]
      exact hit true
  · unfold InnerEnable.execute
    rw [access false]
    exact ss
  · rw [same_controls]
    unfold InnerEnable.execute
    rw [access true]
    exact cc

#print axioms same_controls
#print axioms available
#print axioms unavailable
#print axioms enabled
end
end NiuePay.InnerSelected
