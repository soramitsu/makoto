import InnerHandlers

/-! The read bank is the second state component. A successful helper
can only change next branch type. No successful decoder event changes
the bank. On faults the transfer may replace the entire state. -/
namespace NiuePay.InnerRealized
open InnerPaths InnerRequests InnerChain InnerJoin OperandMachine InnerHandlers
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000
noncomputable section

variable {α : Type}

theorem only_throws (m : Machine (World α)) (s t : Store (World α))
    (events : List Event) (pure : InnerObserve.pure events) (ok : source m events s = .ok t) :
    s = t := by
  induction events with
  | nil => exact Response.ok.inj ok
  | cons e es ih =>
    obtain ⟨f,h⟩ := pure e (by simp)
    have rest : InnerObserve.pure es := fun a mem => pure a (by simp [mem])
    simp only [source,h,sourceAction] at ok
    split at ok
    · contradiction
    · exact ih rest ok

theorem local_reply (r : Registers) (e : Ends α) (s t : Store (World α)) (q : Request)
    (ok : (handlers r e).sail q s = .ok t) : s.state.2 = t.state.2 := by
  simp only [handlers,InnerMasks.install,InnerExpand.install] at ok
  split at ok
  · cases h : InnerMasks.sourceValue q.arguments <;> simp [h,InnerMasks.onSource] at ok
    rw [ok]
  · split at ok
    · rw [InnerExpand.preserves _ _ _ ok]
    · obtain ⟨n,rfl,_⟩ := next_only _ _ _ _ ok
      rfl

theorem helper (m : Machine (World α)) (r : Registers) (e : Ends α) (dec : String)
    (s t : Store (World α)) (k : String) (i : Nat)
    (ok : (machine m r e dec).sail k i s = .ok t) : s.state.2 = t.state.2 := by
  simp only [machine,InnerObserve.install] at ok
  split at ok
  · rw [only_throws _ _ _ _ InnerObserve.simple ok]
  · simp only [scope] at ok
    split at ok
    · contradiction
    · exact local_reply _ _ _ _ _ ok

theorem preserved (m : Machine (World α)) (r : Registers) (e : Ends α) (dec : String)
    (s t : Store (World α)) (a : Action)
    (ok : sourceAction (machine m r e dec) s a = .ok t) : s.state.2 = t.state.2 := by
  cases a with
  | raise => contradiction
  | require q loc =>
    simp only [sourceAction] at ok
    split at ok
    · cases Response.ok.inj ok; rfl
    · contradiction
  | compatible => cases Response.ok.inj ok; rfl
  | helper => exact helper _ _ _ _ _ _ _ _ ok

structure Environment (α : Type) where
  boot : InnerObserve.Boot
  bank : α → String → List Int → Int
  ends : Ends α
  regs : Registers
  lengths : Lengths

def lengths (a : Environment α) :=
  {a.lengths with sme := InnerObserve.query a.boot false InnerObserve.table.sme}

def base (a : Environment α) : Machine (World α) where
  lengths := inputs a.regs (lengths a)
  read s := a.bank s.state.2
  sail _ _ s := .thrown s (.failed "unscoped action")
  emitted _ _ s := ⟨s,some (.failed "unscoped action")⟩

def atDecoder (a : Environment α) (j : Fin 3909) (c : Bool) :=
  machine (InnerObserve.configure (base a) InnerObserve.table a.boot c)
    a.regs a.ends (decoder j).name

theorem state (a : Environment α) (j : Fin 3909) :
    atDecoder a j true = atDecoder a j false := by
  unfold atDecoder
  rw [InnerObserve.configured]

theorem cached (a : Environment α) (j : Fin 3909) (es : List Event) :
    Stable (atDecoder a j false) es := by
  intro x _ s t ok
  have same := preserved _ _ _ _ _ _ _ ok
  funext k args
  change InnerObserve.observe (base a) InnerObserve.table a.boot false t k args =
    InnerObserve.observe (base a) InnerObserve.table a.boot false s k args
  simp only [InnerObserve.observe,base,same]

theorem early (a : Environment α) (j : Fin 3909) (s : Store (World α)) :
    generated (atDecoder a j true) (bodyAt j).early ⟨s,none⟩ =
      encode (source (snapshot (atDecoder a j false) s) (bodyAt j).early s) := by
  rw [state]
  exact simulation _ _ _ (cached _ _ _) (implements _ _ _ _)

def outcome (a : Environment α) (j : Fin 3909) (s : Store (World α)) (c : Bool) :=
  enter (atDecoder a j c) (decoder j) (bodyAt j) a.regs (lengths a) c s

theorem decisions (a : Environment α) (j : Fin 3909) (s : Store (World α)) :
    outcome a j s true = outcome a j s false := by
  unfold outcome
  rw [state]
  exact paths _ (implements _ _ _ _) _ _ _ _ _

theorem reached (a : Environment α) (j : Fin 3909) (s t : Store (World α)) (i : Nat)
    (hit : outcome a j s true = (t,.out (.call i))) :
    outcome a j s false = (t,.out (.call i)) ∧
    ∃ (lt : i < (decoder j).count),
      (labels InnerJoin.inventory)[(decoder j).offset + i]? = some (tag (decoder j) i) ∧
      ∀ ok : OperandSites.atCall (lookup (decoder j) ⟨i,lt⟩) a.regs,
        ∃ vs, vs.length = (lookup (decoder j) ⟨i,lt⟩).program.2.length ∧
        ∀ c, OperandSites.evaluate (lookup (decoder j) ⟨i,lt⟩) a.regs ok c = some (.invoke vs) := by
  rw [decisions] at hit
  exact ⟨hit,(calls _ (implements _ _ _ _) _ _ _ _ _ _ hit).2⟩

#print axioms only_throws
#print axioms local_reply
#print axioms helper
#print axioms preserved
#print axioms state
#print axioms cached
#print axioms early
#print axioms decisions
#print axioms reached
end
end NiuePay.InnerRealized
