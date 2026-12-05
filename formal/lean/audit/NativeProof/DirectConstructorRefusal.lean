import audit.NativeProof.DirectConstructorSequence
import audit.NativeProof.DirectConstructorRefusalSource
import audit.NativeProof.MixedReceipt

namespace NativeProof.DirectConstructorRefusal
open DirectConstructorSequence (entries array)
abbrev TermWire := DirectConstructorSequence.Wire

inductive Step where
  | unsupported | first (child : TermWire) | unknown

/-- Only the first strict operand can be visited with no prior sibling effects.
Sequence operators with the wrong arity return a type error before any operand. -/
def step (t : TermWire) : Step :=
  match entries t with
  | [.str "Infix",_,a,_] | [.str "Let",_,_,a,_]
  | [.str "BNot",a] | [.str "Not",a] | [.str "Neg",a] => .first a
  | [.str "App",h,args] =>
    match entries h, entries args with
    | [.str "Const",.str "decide"],[a] | [.str "Const",.str "Makoto.toBool"],[a]
    | [.str "Const",.str "Makoto.Seq.len"],[a]
    | [.str "Const",.str "Makoto.Seq.update"],[a,_,_]
    | [.str "Const",.str "Makoto.Seq.push"],[a,_]
    | [.str "Const",.str "Makoto.Seq.concat"],[a,_] => .first a
    | [.str "Const",.str "Makoto.Seq.len"],_ | [.str "Const",.str "Makoto.Seq.update"],_
    | [.str "Const",.str "Makoto.Seq.push"],_ | [.str "Const",.str "Makoto.Seq.concat"],_ => .unknown
    | _,_ => .unsupported
  | .str tag :: _ => if DirectConstructorRefusalSource.stops.contains tag then .unsupported else .unknown
  | _ => .unknown

/-- Follow a chain with no completed sibling and stop at its first refusal.
Every node consumes a visit. Children of the final node are skipped. -/
def path : Nat → TermWire → Option Nat
  | 0, _ => none
  | n+1,t => match step t with
    | .unsupported => some 1
    | .first a => (path n a).map (·+1)
    | .unknown => none

inductive Prefix : TermWire → Nat → Prop where
  | last (t) (h : step t = .unsupported) : Prefix t 1
  | child (t a n) (h : step t = .first a) (tail : Prefix a n) : Prefix t (n+1)

theorem reached (t : TermWire) (fuel n : Nat) (ok : path fuel t = some n) : Prefix t n := by
  induction fuel generalizing t n with
  | zero => simp [path] at ok
  | succ fuel ih =>
    cases h : step t with
    | unsupported => simp [path,h] at ok; subst n; exact .last _ h
    | unknown => simp [path,h] at ok
    | first a =>
      simp only [path,h,Option.map_eq_some_iff] at ok
      obtain ⟨_,r,rfl⟩ := ok
      exact .child _ _ _ h (ih a _ r)

/-- Retained terms enter the existing raw scalar parser. Each proposed
omission must instead justify its own refusal directly from its wire tree. -/
inductive Premise where
  | scalar (r : RawGround.Raw) | stopped (t : TermWire)

def kept (ps : List Premise) := ps.filterMap fun
  | .scalar r => some r
  | .stopped _ => none

def visits (fuel : Nat) : Premise → Option (List Nat)
  | .scalar r => some (MixedVisitLimits.hypothesis r)
  | .stopped t => (path fuel t).map List.range

theorem successful_omission (fuel : Nat) (t : TermWire) (ds : List Nat)
    (ok : visits fuel (.stopped t) = some ds) :
    ∃ n, Prefix t n ∧ ds = List.range n := by
  simp [visits] at ok
  obtain ⟨n,r,rfl⟩ := ok
  exact ⟨n,reached t fuel n r,rfl⟩

/-- Preflight and visit counts use the original premise list, including every
recognized omitted subtree. The arithmetic visitor sees the retained list. -/
def eligible (claim : RawGround.Raw) (ps : List Premise) (fuel : Nat) : Bool :=
  match ps.mapM (visits fuel) with
  | none => false
  | some walks =>
    let ds := MixedVisitLimits.term 0 claim ++ walks.flatten
    ps.length ≤ MixedDeclarations.maxHyps &&
      (MixedVisitLimits.walk 0 ds).isSome

theorem original_limits (claim : RawGround.Raw) (ps : List Premise) (fuel : Nat)
    (ok : eligible claim ps fuel = true) :
    ps.length ≤ MixedDeclarations.maxHyps ∧ ∃ ws, ps.mapM (visits fuel) = some ws ∧
      let ds := MixedVisitLimits.term 0 claim ++ ws.flatten
      ds.length ≤ MixedVisitLimits.maxTerms ∧ ∀ d ∈ ds, d ≤ MixedVisitLimits.maxDepth := by
  cases h : ps.mapM (visits fuel) with
  | none => simp [eligible,h] at ok
  | some ws =>
    simp [eligible,h] at ok
    obtain ⟨size,finished⟩ := ok
    let ds := MixedVisitLimits.term 0 claim ++ ws.flatten
    cases ran : MixedVisitLimits.walk 0 ds with
    | none => change (MixedVisitLimits.walk 0 ds).isSome = true at finished; simp [ran] at finished
    | some n =>
      have limits := (MixedVisitLimits.walk_iff 0 ds (Nat.zero_le _) n).mp ran
      exact ⟨size,ws,rfl,by simpa only [Nat.zero_add,ds] using limits.2.1,limits.2.2⟩

def replay (ds : List MixedDeclarations.Decl) (claim : RawGround.Raw) (ps : List Premise)
    (depth : Nat) (hints : Scheduler.Hints) (fuel : Nat) (k : DirectAffineGoal.Kernel) (kernelFuel : Nat)
    (read : EvidenceReplay.Bytes → Option EvidenceReplay.Cert) (expected : EvidenceReplay.Expected)
    (bytes : EvidenceReplay.Bytes) :=
  if eligible claim ps depth then
    MixedReceipt.replaySource ds claim (kept ps) depth hints fuel k kernelFuel read expected bytes
  else none

def original (depth : Nat) (env : RawGround.Env) (meaning : TermWire → Prop) : Premise → Prop
  | .scalar r => DirectFormula.original depth r env = some (.p true)
  | .stopped t => meaning t

theorem checked_bytes (ds : List MixedDeclarations.Decl) (claim : RawGround.Raw) (ps : List Premise)
    (depth : Nat) (hints : Scheduler.Hints) (fuel : Nat) (k : DirectAffineGoal.Kernel) (kernelFuel : Nat)
    (read : EvidenceReplay.Bytes → Option EvidenceReplay.Cert) (expected : EvidenceReplay.Expected)
    (bytes : EvidenceReplay.Bytes) (ok : replay ds claim ps depth hints fuel k kernelFuel read expected bytes = some ())
    (rho : Nat → BinderRead.Source α) (typed : MixedDeclarations.Typed ds rho)
    (meaning : TermWire → Prop) (holds : ∀ p ∈ ps, original depth (MixedGoal.sourceEnv ds rho) meaning p) :
    DirectFormula.original depth claim (MixedGoal.sourceEnv ds rho) = some (.p true) := by
  unfold replay at ok
  split at ok
  · apply MixedReceipt.checked_bytes ds claim (kept ps) depth hints fuel k kernelFuel read expected bytes ok rho typed
    intro r hr
    obtain ⟨p,member,same⟩ := List.mem_filterMap.mp hr
    cases p with
    | stopped => contradiction
    | scalar a => cases same; exact holds _ member
  · contradiction

theorem quantifier (tag : String) (q : tag = "Forall" ∨ tag = "Exists")
    (binder carrier body : TermWire) (fuel : Nat) :
    visits (fuel+1) (.stopped (array [.str tag,binder,carrier,body])) = some [0] := by
  rcases q with rfl | rfl <;> rfl

theorem guarded_controls :
    let q := array [.str "Forall",.null,.null,.null]
    visits 2 (.stopped (array [.str "Not",q])) = some [0,1] ∧
    visits 1 (.stopped (array [.str "Not",q])) = none ∧
    visits 2 (.stopped (DirectConstructorSequence.app "Makoto.Seq.len" [q,q])) = none ∧
    visits 2 (.stopped (DirectConstructorSequence.app "unused" [q])) = some [0] := by
  decide

end NativeProof.DirectConstructorRefusal
